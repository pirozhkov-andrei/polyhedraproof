import K12.Encode.Builder
import Std.Data.HashMap.Lemmas

/-!
# Soundness of the builder primitives

The assignment of the soundness proof gives each variable the value of its definition:
`σ st v = evalE (st.defs[v-1])`, where the definitions are closed expressions over the bracket
bits `x` and the orientation bits `s`. The invariant `Good` says that every clause emitted so
far holds under `σ`, that its literals are allocated variables, and that every memo entry is a
valid literal with the value prescribed for its role by `val`. Each primitive preserves it;
`Ext` records that the variables allocated earlier keep their definitions, so values of
literals held across a step do not change.
-/

namespace K12.Encode

namespace Sound

variable (x : Nat → Nat → Nat → Nat → Bool) (s : Nat → Bool)

/-- The value of a definition. -/
def evalE : BExpr → Bool
  | .ff => false
  | .bracket a b c d => x a b c d
  | .orient f => s f
  | .neg e => !evalE e
  | .xor e₁ e₂ => evalE e₁ ^^ evalE e₂
  | .and e₁ e₂ => evalE e₁ && evalE e₂

/-- The assignment: every variable takes the value of its definition. -/
def σ (st : St) : Assignment := fun v => evalE x s ((st.defs[v - 1]?).getD .ff)

/-- A literal of an allocated variable. -/
def Valid (st : St) (l : Int) : Prop := l ≠ 0 ∧ l.natAbs ≤ st.defs.size

/-- The XOR of the values of a list of literals. -/
def xorVal (τ : Assignment) (lits : List Int) : Bool :=
  lits.foldr (fun l acc => litValue τ l ^^ acc) false

/-- The invariant of the emission, relative to the prescribed values `val` of the roles. -/
structure Good (val : Role → Bool) (st : St) : Prop where
  clauses : ∀ c ∈ st.clauses, (∀ l ∈ c, Valid st l) ∧ Clause.Eval (σ x s st) c
  memo : ∀ r l, st.memo[r]? = some l → Valid st l ∧ litValue (σ x s st) l = val r

/-- `st'` extends `st`: the variables of `st` keep their definitions. -/
structure Ext (st st' : St) : Prop where
  size_le : st.defs.size ≤ st'.defs.size
  get : ∀ i < st.defs.size, st'.defs[i]? = st.defs[i]?

/-- A step that returns a literal with the value `b`. -/
structure LitOk (val : Role → Bool) (st : St) (r : Int × St) (b : Bool) : Prop where
  good : Good x s val r.2
  ext : Ext st r.2
  valid : Valid r.2 r.1
  value : litValue (σ x s r.2) r.1 = b

/-- A step that returns no literal. -/
structure StOk (val : Role → Bool) (st st' : St) : Prop where
  good : Good x s val st'
  ext : Ext st st'

/-! ## Literals and extension -/

theorem litValue_neg (τ : Assignment) {l : Int} (h : l ≠ 0) : litValue τ (-l) = !litValue τ l := by
  unfold litValue
  by_cases hl : 0 < l
  · have : ¬ (0 < -l) := by omega
    rw [ite_eq_right this, ite_eq_left hl]
    congr 2
    omega
  · have : 0 < -l := by omega
    rw [ite_eq_left this, ite_eq_right hl, Bool.not_not]
    congr 1
    omega

theorem Valid.neg {st : St} {l : Int} (h : Valid st l) : Valid st (-l) :=
  ⟨by have := h.1; omega, by rw [Int.natAbs_neg]; exact h.2⟩

theorem Ext.refl (st : St) : Ext st st := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {a b c : St} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h₁.size_le h₂.size_le, fun i hi => by
    rw [h₂.get i (Nat.lt_of_lt_of_le hi h₁.size_le), h₁.get i hi]⟩

theorem Ext.of_defs {st st' : St} (h : st'.defs = st.defs) : Ext st st' :=
  ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]⟩

theorem Ext.valid {st st' : St} (h : Ext st st') {l : Int} (hl : Valid st l) : Valid st' l :=
  ⟨hl.1, Nat.le_trans hl.2 h.size_le⟩

theorem Ext.σ_eq {st st' : St} (h : Ext st st') {v : Nat} (hv : 1 ≤ v) (hv' : v ≤ st.defs.size) :
    σ x s st' v = σ x s st v := by
  unfold σ
  rw [h.get (v - 1) (by omega)]

theorem Ext.lit {st st' : St} (h : Ext st st') {l : Int} (hl : Valid st l) :
    litValue (σ x s st') l = litValue (σ x s st) l := by
  have h1 := hl.1
  have h2 := hl.2
  unfold litValue
  split
  · rw [h.σ_eq x s (by omega) (by omega)]
  · rw [h.σ_eq x s (by omega) (by omega)]

theorem Ext.clause {st st' : St} (h : Ext st st') {c : Clause} (hc : ∀ l ∈ c, Valid st l)
    (he : Clause.Eval (σ x s st) c) : Clause.Eval (σ x s st') c := by
  obtain ⟨l, hl, hv⟩ := he
  exact ⟨l, hl, by rw [h.lit x s (hc l hl)]; exact hv⟩

theorem Ext.xorVal {st st' : St} (h : Ext st st') {lits : List Int}
    (hv : ∀ l ∈ lits, Valid st l) : xorVal (σ x s st') lits = xorVal (σ x s st) lits := by
  induction lits with
  | nil => rfl
  | cons a l ih =>
    simp only [Sound.xorVal, List.foldr_cons] at ih ⊢
    rw [h.lit x s (hv a (List.mem_cons_self ..)), ih (fun l hl => hv l (List.mem_cons_of_mem _ hl))]

/-- `Good` is preserved by a step that only adds variables and keeps memo and clauses. -/
theorem Good.of_ext {val : Role → Bool} {st st' : St} (hg : Good x s val st) (h : Ext st st')
    (hc : st'.clauses = st.clauses) (hm : st'.memo = st.memo) : Good x s val st' where
  clauses c hc' := by
    rw [hc] at hc'
    obtain ⟨hv, he⟩ := hg.clauses c hc'
    exact ⟨fun l hl => h.valid (hv l hl), h.clause x s hv he⟩
  memo r l hr := by
    rw [hm] at hr
    obtain ⟨hv, he⟩ := hg.memo r l hr
    exact ⟨h.valid hv, by rw [h.lit x s hv]; exact he⟩

theorem evalE_litExpr (st : St) (l : Int) :
    evalE x s (st.litExpr l) = litValue (σ x s st) l := by
  unfold St.litExpr litValue σ
  split
  · rw [Array.getD_eq_getD_getElem?]
  · simp only [evalE, Array.getD_eq_getD_getElem?]

theorem evalE_xorExpr (es : List BExpr) :
    evalE x s (xorExpr es) = es.foldr (fun e acc => evalE x s e ^^ acc) false := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [xorExpr, List.foldr_cons, evalE] at ih ⊢; rw [ih]

theorem evalE_xorExpr_lits (st : St) (lits : List Int) :
    evalE x s (xorExpr (lits.map st.litExpr)) = xorVal (σ x s st) lits := by
  rw [evalE_xorExpr]
  induction lits with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, xorVal] at ih ⊢; rw [ih, evalE_litExpr]

theorem xorVal_append (τ : Assignment) (a b : List Int) :
    xorVal τ (a ++ b) = (xorVal τ a ^^ xorVal τ b) := by
  induction a with
  | nil => simp [xorVal]
  | cons l a ih =>
    simp only [List.cons_append, xorVal, List.foldr_cons] at ih ⊢; rw [ih, Bool.xor_assoc]

/-! ## Primitives -/

theorem newVar_ext (st : St) (e : BExpr) : Ext st (st.newVar e).2 :=
  ⟨by simp [St.newVar], fun i hi => by
    simp only [St.newVar, Array.getElem?_push]
    rw [ite_eq_right (by omega)]⟩

theorem newVar_valid (st : St) (e : BExpr) : Valid (st.newVar e).2 (st.newVar e).1 := by
  simp only [Valid, St.newVar, Array.size_push]
  omega

theorem newVar_value (st : St) (e : BExpr) :
    litValue (σ x s (st.newVar e).2) (st.newVar e).1 = evalE x s e := by
  simp only [litValue, St.newVar, σ, Array.getElem?_push]
  rw [ite_eq_left (by omega)]
  simp

theorem newVar_good {val : Role → Bool} (st : St) (e : BExpr) (hg : Good x s val st) :
    Good x s val (st.newVar e).2 :=
  hg.of_ext x s (newVar_ext st e) rfl rfl

theorem mem_dedupAux (a : Int) : ∀ (l seen : List Int), a ∈ St.dedupAux l seen ↔ a ∈ l ∨ a ∈ seen
  | [], seen => by simp [St.dedupAux]
  | b :: l, seen => by
    unfold St.dedupAux
    split
    · rename_i h
      rw [mem_dedupAux a l seen]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · subst h1; exact Or.inr (List.contains_iff_mem.mp h)
        · exact Or.inl h1
        · exact Or.inr h1
    · rw [mem_dedupAux a l (b :: seen)]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
      · rintro ((h1 | h1) | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

theorem mem_dedup (a : Int) (l : List Int) : a ∈ St.dedup l ↔ a ∈ l := by
  simp [St.dedup, mem_dedupAux]

theorem addClause_ok {val : Role → Bool} (st : St) (lits : List Int) (hg : Good x s val st)
    (hv : ∀ l ∈ lits, Valid st l) (he : Clause.Eval (σ x s st) lits) :
    StOk x s val st (st.addClause lits) := by
  unfold St.addClause
  dsimp only
  split
  · exact ⟨hg, Ext.refl st⟩
  · refine ⟨⟨fun c hc => ?_, hg.memo⟩, Ext.of_defs rfl⟩
    simp only [Array.mem_push] at hc
    rcases hc with hc | hc
    · exact hg.clauses c hc
    · subst hc
      refine ⟨fun l hl => hv l ((mem_dedup l lits).mp hl), ?_⟩
      obtain ⟨l, hl, hl'⟩ := he
      exact ⟨l, (mem_dedup l lits).mpr hl, hl'⟩

theorem StOk.trans {val : Role → Bool} {a b c : St} (h₁ : StOk x s val a b)
    (h₂ : StOk x s val b c) :
    StOk x s val a c := ⟨h₂.good, h₁.ext.trans h₂.ext⟩

/-- A forbidding clause holds unless the literals take exactly the forbidden values. -/
theorem forbid_eval (τ : Assignment) :
    ∀ (lits : List Int) (bits : List Bool), lits.length = bits.length → (∀ l ∈ lits, l ≠ 0) →
    ¬ Clause.Eval τ (List.zipWith (fun l b => if b then -l else l) lits bits) →
    xorVal τ lits = parity bits
  | [], [], _, _, _ => rfl
  | l :: ls, b :: bs, hlen, hnz, hne => by
    simp only [List.zipWith_cons_cons, Clause.Eval, List.mem_cons, exists_eq_or_imp,
      not_or] at hne
    have hrest := forbid_eval τ ls bs (by simpa using hlen)
      (fun l hl => hnz l (List.mem_cons_of_mem _ hl)) hne.2
    have hl : litValue τ l = b := by
      have h0 := hne.1
      have hl0 := hnz l (List.mem_cons_self ..)
      cases b <;> simp_all [litValue_neg]
    simp only [xorVal, List.foldr_cons, parity] at hrest ⊢
    rw [hl, hrest]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem mem_forbidClause : ∀ (lits : List Int) (bits : List Bool) (c : Int),
    c ∈ List.zipWith (fun l b => if b then -l else l) lits bits → ∃ l ∈ lits, c = l ∨ c = -l
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | l :: ls, b :: bs, c, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨l, List.mem_cons_self .., by cases b <;> simp_all⟩
    · obtain ⟨l', hl', h'⟩ := mem_forbidClause ls bs c h
      exact ⟨l', List.mem_cons_of_mem _ hl', h'⟩

theorem length_of_mem_allBits : ∀ (k : Nat) (bits : List Bool), bits ∈ allBits k → bits.length = k
  | 0, bits, h => by simp [allBits] at h; subst h; rfl
  | k + 1, bits, h => by
    simp only [allBits, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp [length_of_mem_allBits k b hb]

theorem forbidOdd_ok {val : Role → Bool} (st : St) (lits : List Int) (rhs : Bool)
    (hg : Good x s val st) (hv : ∀ l ∈ lits, Valid st l) (hx : xorVal (σ x s st) lits = rhs) :
    StOk x s val st (st.forbidOdd lits rhs) := by
  unfold St.forbidOdd
  suffices ∀ (L : List (List Bool)) (st' : St), (∀ b ∈ L, b.length = lits.length) →
      StOk x s val st st' →
      StOk x s val st
        (L.foldl (fun st bits => if parity bits != rhs then st.forbid lits bits else st) st') from
    this _ st (fun b hb => length_of_mem_allBits _ b hb) ⟨hg, Ext.refl st⟩
  intro L
  induction L with
  | nil => intro st' _ h; exact h
  | cons bits L ih =>
    intro st' hlen h
    simp only [List.foldl_cons]
    apply ih _ (fun b hb => hlen b (List.mem_cons_of_mem _ hb))
    split
    · rename_i hp
      have hv' : ∀ l ∈ lits, Valid st' l := fun l hl => h.ext.valid (hv l hl)
      refine h.trans x s (addClause_ok x s st' _ h.good ?_ ?_)
      · intro l hl
        obtain ⟨a, ha, h | h⟩ := mem_forbidClause lits bits l hl
        · rw [h]; exact hv' a ha
        · rw [h]; exact (hv' a ha).neg
      · apply Classical.byContradiction
        intro hne
        have := forbid_eval (σ x s st') lits bits (hlen bits (List.mem_cons_self ..)).symm
          (fun l hl => (hv' l hl).1) hne
        rw [h.ext.xorVal x s hv, hx] at this
        simp [this] at hp
    · exact h

theorem assertXor_ok {val : Role → Bool} :
    ∀ (st : St) (lits : List Int) (rhs : Bool), Good x s val st → (∀ l ∈ lits, Valid st l) →
    xorVal (σ x s st) lits = rhs → StOk x s val st (st.assertXor lits rhs)
  | st, a :: b :: c :: d :: e :: rest, rhs, hg, hv, hx => by
    rw [St.assertXor]
    have hva := hv a (by simp)
    have hvb := hv b (by simp)
    have hvc := hv c (by simp)
    generalize hr : st.newVar (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c]) = r
    have e1 := newVar_ext st (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c])
    have v1 := newVar_valid st (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c])
    have x1 := newVar_value x s st (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c])
    have g1 := newVar_good x s st (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c]) hg
    rw [hr] at e1 v1 x1 g1
    simp only [evalE_xorExpr, List.foldr_cons, List.foldr_nil, evalE_litExpr,
      Bool.xor_false] at x1
    have h2 := forbidOdd_ok x s r.2 [a, b, c, r.1] false g1
      (by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact e1.valid hva
        · exact e1.valid hvb
        · exact e1.valid hvc
        · exact v1)
      (by
        simp only [xorVal, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        rw [e1.lit x s hva, e1.lit x s hvb, e1.lit x s hvc, x1]
        generalize litValue (σ x s st) a = A
        generalize litValue (σ x s st) b = B
        generalize litValue (σ x s st) c = C
        cases A <;> cases B <;> cases C <;> rfl)
    have hrest : ∀ l ∈ r.1 :: d :: e :: rest, Valid (r.2.forbidOdd [a, b, c, r.1] false) l := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact h2.ext.valid v1
      · exact h2.ext.valid (e1.valid (hv l (by simp_all)))
    have h3 := assertXor_ok _ (r.1 :: d :: e :: rest) rhs h2.good hrest (by
      rw [← hx]
      have ed := e1.trans h2.ext
      have hv' : ∀ l ∈ d :: e :: rest, Valid st l := fun l hl => hv l (by simp_all)
      simp only [xorVal, List.foldr_cons] at hv' ⊢
      rw [h2.ext.lit x s v1, x1]
      have := ed.xorVal x s (lits := d :: e :: rest) hv'
      simp only [xorVal, List.foldr_cons] at this
      rw [this]
      simp only [Bool.xor_assoc])
    exact ⟨h3.good, e1.trans (h2.ext.trans h3.ext)⟩
  | st, [], rhs, hg, hv, hx
  | st, [_], rhs, hg, hv, hx
  | st, [_, _], rhs, hg, hv, hx
  | st, [_, _, _], rhs, hg, hv, hx
  | st, [_, _, _, _], rhs, hg, hv, hx => by
    rw [St.assertXor]
    all_goals first | exact forbidOdd_ok x s st _ rhs hg hv hx | (intros; simp_all)
termination_by _ lits => lits.length

theorem defineXor_ok {val : Role → Bool} (st : St) (lits : List Int) (hg : Good x s val st)
    (hv : ∀ l ∈ lits, Valid st l) :
    LitOk x s val st (st.defineXor lits) (xorVal (σ x s st) lits) := by
  unfold St.defineXor
  split
  · rename_i l
    exact ⟨hg, Ext.refl st, hv l (by simp), by simp [xorVal]⟩
  · generalize hr : st.newVar (xorExpr (lits.map st.litExpr)) = r
    have e1 := newVar_ext st (xorExpr (lits.map st.litExpr))
    have v1 := newVar_valid st (xorExpr (lits.map st.litExpr))
    have x1 := newVar_value x s st (xorExpr (lits.map st.litExpr))
    have g1 := newVar_good x s st (xorExpr (lits.map st.litExpr)) hg
    rw [hr, evalE_xorExpr_lits] at x1
    rw [hr] at e1 v1 g1
    have h2 := assertXor_ok x s r.2 (lits ++ [r.1]) false g1
      (by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact e1.valid (hv l hl)
        · simp only [List.mem_singleton] at hl; subst hl; exact v1)
      (by
        rw [xorVal_append, e1.xorVal x s hv]
        simp [xorVal, x1])
    exact ⟨h2.good, e1.trans h2.ext, h2.ext.valid v1, by rw [h2.ext.lit x s v1, x1]⟩

theorem defineAnd_ok {val : Role → Bool} (st : St) (a b : Int) (hg : Good x s val st)
    (ha : Valid st a) (hb : Valid st b) :
    LitOk x s val st (st.defineAnd a b) (litValue (σ x s st) a && litValue (σ x s st) b) := by
  unfold St.defineAnd
  generalize hr : st.newVar (.and (st.litExpr a) (st.litExpr b)) = r
  have e1 := newVar_ext st (.and (st.litExpr a) (st.litExpr b))
  have v1 := newVar_valid st (.and (st.litExpr a) (st.litExpr b))
  have x1 := newVar_value x s st (.and (st.litExpr a) (st.litExpr b))
  have g1 := newVar_good x s st (.and (st.litExpr a) (st.litExpr b)) hg
  rw [hr] at e1 v1 x1 g1
  simp only [evalE, evalE_litExpr] at x1
  have ha1 := e1.valid ha
  have hb1 := e1.valid hb
  have la := e1.lit x s ha
  have lb := e1.lit x s hb
  have ln := litValue_neg (σ x s r.2) v1.1
  have vn := v1.neg
  have h1 := addClause_ok x s r.2 [-r.1, a] g1
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | h <;> rw [h] <;> assumption)
    (by
      cases hq : litValue (σ x s r.2) a
      · refine ⟨-r.1, by simp, ?_⟩
        rw [ln, x1, ← la, hq]; simp
      · exact ⟨a, by simp, hq⟩)
  have vn1 := h1.ext.valid v1.neg
  have hb2 := h1.ext.valid hb1
  have h2 := addClause_ok x s _ [-r.1, b] h1.good
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | h <;> rw [h] <;> assumption)
    (by
      cases hq : litValue (σ x s r.2) b
      · refine ⟨-r.1, by simp, ?_⟩
        rw [h1.ext.lit x s v1.neg, ln, x1, ← lb, hq]; simp
      · exact ⟨b, by simp, by rw [h1.ext.lit x s hb1, hq]⟩)
  have e12 := h1.ext.trans h2.ext
  have w1 := e12.valid v1
  have w2 := e12.valid ha1.neg
  have w3 := e12.valid hb1.neg
  have h3 := addClause_ok x s _ [r.1, -a, -b] h2.good
    (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | h | h <;> rw [h] <;> assumption)
    (by
      cases hqa : litValue (σ x s r.2) a
      · refine ⟨-a, by simp, ?_⟩
        rw [e12.lit x s ha1.neg, litValue_neg _ ha1.1, hqa]; rfl
      · cases hqb : litValue (σ x s r.2) b
        · refine ⟨-b, by simp, ?_⟩
          rw [e12.lit x s hb1.neg, litValue_neg _ hb1.1, hqb]; rfl
        · refine ⟨r.1, by simp, ?_⟩
          rw [e12.lit x s v1, x1, ← la, ← lb, hqa, hqb]; rfl)
  have e123 := e12.trans h3.ext
  exact ⟨h3.good, e1.trans e123, e123.valid v1, by rw [e123.lit x s v1, x1]⟩

theorem memoize_ok {val : Role → Bool} (st : St) (r : Role) (create : St → Int × St)
    (hg : Good x s val st) (hc : LitOk x s val st (create st) (val r)) :
    LitOk x s val st (st.memoize r create) (val r) := by
  unfold St.memoize
  split
  · rename_i l hl
    obtain ⟨hv, he⟩ := hg.memo r l hl
    exact ⟨hg, Ext.refl st, hv, he⟩
  · dsimp only
    refine ⟨⟨hc.good.clauses, fun r' l hl => ?_⟩, ⟨hc.ext.size_le, hc.ext.get⟩, hc.valid, hc.value⟩
    simp only [Std.HashMap.getElem?_insert] at hl
    split at hl
    · rename_i h
      simp only [beq_iff_eq] at h
      subst h
      cases hl
      exact ⟨hc.valid, hc.value⟩
    · exact hc.good.memo r' l hl

theorem good_empty (val : Role → Bool) : Good x s val St.empty where
  clauses c hc := by simp [St.empty] at hc
  memo r l hr := by simp [St.empty] at hr

end Sound

end K12.Encode
