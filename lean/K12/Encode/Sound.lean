import K12.Encode.Formula
import K12.Encode.Spec
import K12.Encode.SoundBuilder

/-!
# Soundness of the encoder: `Spec` gives a satisfying assignment

`formula_satisfiable_of_spec`: if the bracket bits `x` and orientation bits `s` satisfy
`Spec m φ x s`, the formula `formula m φ` is satisfiable. The proof is generic in the map
(it needs only `MapData.WellFormed`), and follows the witness mode of the Python encoder:
every variable gets the value of its definition (`Sound.σ`), and each emitted clause is shown
to hold when it is emitted (`Sound.Good`). Definitional clauses (Layer S and the gate clauses
of the auxiliary variables) hold by construction; the clauses of layers H, A, B, I and the
gauge hold by the corresponding field of `Spec`.
-/

namespace K12.Encode

namespace Sound

variable (x : BracketBits) (s : Nat → Bool) (m : MapData)

/-- The value prescribed for each named variable. -/
def roleVal : Role → Bool
  | .bracket a b c d => x a b c d
  | .order i j k l => Spec.o x i j k l
  | .cut b u v => Spec.d x m b u v
  | .onb a b p =>
    Spec.ord x a b p (m.endPair a b).1 ^^ (Spec.ord x a b p (m.endPair a b).2 ^^ false)
  | .turn f a b => Spec.ord x f a (m.farEnd f a b) b ^^
      (Spec.ord x f b a (m.farEnd f b a) ^^ (Spec.X x 0 f a b ^^ (s f ^^ false)))
  | .orient f => s f

/-- Membership in a short explicit list of valid literals. -/
syntax "valid_tac" : tactic
-- A local proof tactic: `hygiene false` lets it name the hypotheses `l` and `hl` it introduces.
set_option hygiene false in
macro_rules
  | `(tactic| valid_tac) => `(tactic|
      (intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
       obtain rfl | rfl | rfl | rfl | rfl := hl <;> assumption))

theorem LitOk.at {val : Role → Bool} {st st' : St} {r : Int × St} {b : Bool}
    (h : LitOk x s val st r b) (e : Ext r.2 st') :
    Valid st' r.1 ∧ litValue (σ x s st') r.1 = b :=
  ⟨e.valid h.valid, by rw [e.lit x s h.valid, h.value]⟩

theorem foldl_good {α : Type} (P : St → Prop) (f : St → α → St) :
    ∀ (l : List α) (st : St), P st → (∀ st a, a ∈ l → P st → P (f st a)) → P (l.foldl f st)
  | [], _, h, _ => h
  | a :: l, st, h, hf =>
    foldl_good P f l (f st a) (hf st a (List.mem_cons_self ..) h)
      (fun st b hb => hf st b (List.mem_cons_of_mem _ hb))

/-! ## Named variables -/

section vars

variable {x s m}

theorem bracketVar_ok (st : St) (a b c d : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (st.bracketVar a b c d) (x a b c d) :=
  memoize_ok x s st (.bracket a b c d) _ hg
    ⟨newVar_good x s st _ hg, newVar_ext st _, newVar_valid st _, newVar_value x s st _⟩

theorem bracketLit_ok (st : St) (a b c d : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (st.bracketLit a b c d) (Spec.X x a b c d) := by
  have h := bracketVar_ok (m := m) st (sort4 a b c d).1 (sort4 a b c d).2.1 (sort4 a b c d).2.2.1
    (sort4 a b c d).2.2.2 hg
  unfold St.bracketLit Spec.X
  dsimp only
  split
  · rename_i hp
    exact ⟨h.good, h.ext, h.valid.neg, by rw [litValue_neg _ h.valid.1, h.value, hp]; simp⟩
  · rename_i hp
    exact ⟨h.good, h.ext, h.valid, by rw [h.value]; simp [hp]⟩

theorem createOrder_ok (st : St) (i j k l : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.createOrder i j k l st) (Spec.o x i j k l) := by
  unfold St.createOrder
  dsimp only
  have h1 := bracketLit_ok (m := m) st 0 i j k hg
  generalize st.bracketLit 0 i j k = r1 at h1 ⊢
  have h2 := bracketLit_ok (m := m) r1.2 0 i j l h1.good
  generalize r1.2.bracketLit 0 i j l = r2 at h2 ⊢
  have h3 := bracketLit_ok (m := m) r2.2 i j k l h2.good
  generalize r2.2.bracketLit i j k l = r3 at h3 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  have va3 := h3.valid
  have xa3 := h3.value
  generalize he : xorExpr [r3.2.litExpr r1.1, r3.2.litExpr r2.1, r3.2.litExpr r3.1] = e
  have e4 := newVar_ext r3.2 e
  have v4 := newVar_valid r3.2 e
  have x4 := newVar_value x s r3.2 e
  have g4 := newVar_good x s r3.2 e h3.good
  generalize r3.2.newVar e = r4 at e4 v4 x4 g4 ⊢
  rw [← he] at x4
  simp only [evalE_xorExpr, List.foldr_cons, List.foldr_nil, evalE_litExpr, xa1, xa2, xa3] at x4
  have w1 := e4.valid va1
  have w2 := e4.valid va2
  have w3 := e4.valid va3
  have h5 := assertXor_ok x s r4.2 [r4.1, r1.1, r2.1, r3.1] false g4 (by valid_tac) (by
    simp only [xorVal, List.foldr_cons, List.foldr_nil]
    rw [x4, e4.lit x s va1, e4.lit x s va2, e4.lit x s va3, xa1, xa2, xa3]
    generalize Spec.X x 0 i j k = A
    generalize Spec.X x 0 i j l = B
    generalize Spec.X x i j k l = C
    cases A <;> cases B <;> cases C <;> rfl)
  refine ⟨h5.good, h1.ext.trans (h2.ext.trans (h3.ext.trans (e4.trans h5.ext))),
    h5.ext.valid v4, ?_⟩
  rw [h5.ext.lit x s v4, x4, Spec.o]
  simp only [Bool.xor_false, Bool.xor_assoc]

theorem orderVar_ok (st : St) (i j k l : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (st.orderVar i j k l) (Spec.o x i j k l) :=
  memoize_ok x s st (.order i j k l) _ hg (createOrder_ok st i j k l hg)

theorem orderLit_ok (st : St) (i j k l : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (st.orderLit i j k l) (Spec.ord x i j k l) := by
  unfold St.orderLit Spec.ord
  by_cases h1 : j < i <;> by_cases h2 : l < k <;> simp only [h1, h2, ite_true, ite_false] <;>
  · first
    | (have h := orderVar_ok (m := m) st j i l k hg
       exact ⟨h.good, h.ext, h.valid, by simp [h.value]⟩)
    | (have h := orderVar_ok (m := m) st j i k l hg
       exact ⟨h.good, h.ext, h.valid.neg, by simp [litValue_neg _ h.valid.1, h.value]⟩)
    | (have h := orderVar_ok (m := m) st i j l k hg
       exact ⟨h.good, h.ext, h.valid.neg, by simp [litValue_neg _ h.valid.1, h.value]⟩)
    | (have h := orderVar_ok (m := m) st i j k l hg
       exact ⟨h.good, h.ext, h.valid, by simp [h.value]⟩)

theorem createCut_ok (st : St) (b u v : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.createCut b (m.cutPoint b) u v st) (Spec.d x m b u v) := by
  unfold St.createCut
  dsimp only
  have h1 := bracketLit_ok (m := m) st 0 b u v hg
  generalize st.bracketLit 0 b u v = r1 at h1 ⊢
  have h2 := bracketLit_ok (m := m) r1.2 0 b (m.cutPoint b) u h1.good
  generalize r1.2.bracketLit 0 b (m.cutPoint b) u = r2 at h2 ⊢
  have h3 := bracketLit_ok (m := m) r2.2 0 b (m.cutPoint b) v h2.good
  generalize r2.2.bracketLit 0 b (m.cutPoint b) v = r3 at h3 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  have va3 := h3.valid
  have xa3 := h3.value
  have h4 := defineXor_ok x s r3.2 [r1.1, r2.1, r3.1] h3.good (by valid_tac)
  refine ⟨h4.good, h1.ext.trans (h2.ext.trans (h3.ext.trans h4.ext)), h4.valid, ?_⟩
  rw [h4.value]
  simp only [xorVal, List.foldr_cons, List.foldr_nil, xa1, xa2, xa3, Spec.d, Bool.xor_false,
    Bool.xor_assoc]

theorem cutVar_ok (st : St) (b u v : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (st.cutVar b (m.cutPoint b) u v) (Spec.d x m b u v) :=
  memoize_ok x s st (.cut b u v) _ hg (createCut_ok st b u v hg)

theorem createOnb_ok (st : St) (a b p : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.createOnb m a b p st) (roleVal x s m (.onb a b p)) := by
  unfold St.createOnb
  dsimp only
  have h1 := orderLit_ok (m := m) st a b p (m.endPair a b).1 hg
  generalize st.orderLit a b p (m.endPair a b).1 = r1 at h1 ⊢
  have h2 := orderLit_ok (m := m) r1.2 a b p (m.endPair a b).2 h1.good
  generalize r1.2.orderLit a b p (m.endPair a b).2 = r2 at h2 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s h2.ext
  have va2 := h2.valid
  have xa2 := h2.value
  have h3 := defineXor_ok x s r2.2 [r1.1, r2.1] h2.good (by valid_tac)
  refine ⟨h3.good, h1.ext.trans (h2.ext.trans h3.ext), h3.valid, ?_⟩
  rw [h3.value]
  simp only [xorVal, List.foldr_cons, List.foldr_nil, xa1, xa2, roleVal]

theorem boundaryBit_ok (st : St) (f a p : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.boundaryBit m st f a p)
      (roleVal x s m (.onb (min f a) (max f a) p)) :=
  memoize_ok x s st (.onb (min f a) (max f a) p) _ hg (createOnb_ok st _ _ p hg)

theorem createTurn_ok (st : St) (f a b : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.createTurn m f a b st) (roleVal x s m (.turn f a b)) := by
  unfold St.createTurn
  dsimp only
  have h0 := memoize_ok x s st (.orient f) (St.createOrient f) hg
    ⟨newVar_good x s st _ hg, newVar_ext st _, newVar_valid st _, newVar_value x s st _⟩
  generalize st.memoize (.orient f) (St.createOrient f) = r0 at h0 ⊢
  have h1 := orderLit_ok (m := m) r0.2 f a (m.farEnd f a b) b h0.good
  generalize r0.2.orderLit f a (m.farEnd f a b) b = r1 at h1 ⊢
  have h2 := orderLit_ok (m := m) r1.2 f b a (m.farEnd f b a) h1.good
  generalize r1.2.orderLit f b a (m.farEnd f b a) = r2 at h2 ⊢
  have h3 := bracketLit_ok (m := m) r2.2 0 f a b h2.good
  generalize r2.2.bracketLit 0 f a b = r3 at h3 ⊢
  obtain ⟨va0, xa0⟩ := h0.at x s (h1.ext.trans (h2.ext.trans h3.ext))
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  have va3 := h3.valid
  have xa3 := h3.value
  have h4 := defineXor_ok x s r3.2 [r1.1, r2.1, r3.1, r0.1] h3.good (by valid_tac)
  refine ⟨h4.good, h0.ext.trans (h1.ext.trans (h2.ext.trans (h3.ext.trans h4.ext))), h4.valid, ?_⟩
  rw [h4.value]
  simp only [xorVal, List.foldr_cons, List.foldr_nil, xa0, xa1, xa2, xa3, roleVal]

theorem cornerLit_ok (st : St) (f a b : Nat) (hg : Good x s (roleVal x s m) st) :
    LitOk x s (roleVal x s m) st (St.cornerLit m st f a b) (Spec.refl x s m f a b) := by
  unfold St.cornerLit
  dsimp only
  have h := memoize_ok x s st (.turn f (m.cornerPair f a b).1 (m.cornerPair f a b).2) _ hg
    (createTurn_ok st f _ _ hg)
  refine ⟨h.good, h.ext, h.valid.neg, ?_⟩
  rw [litValue_neg _ h.valid.1, h.value]
  simp only [roleVal, Spec.refl, Spec.negTurn, Bool.xor_false]
  generalize Spec.ord _ _ _ _ _ = A
  generalize Spec.ord _ _ _ _ _ = B
  generalize Spec.X _ _ _ _ _ = C
  cases A <;> cases B <;> cases C <;> cases s f <;> rfl

end vars

/-! ## Facts about the map functions -/

theorem thirdOf_comm (t : Nat × Nat × Nat) (i j : Nat) :
    MapData.thirdOf t i j = MapData.thirdOf t j i := by
  unfold MapData.thirdOf
  rw [Bool.and_comm (t.1 != i), Bool.and_comm (t.2.1 != i)]

theorem endPair_comm (i j : Nat) : m.endPair i j = m.endPair j i := by
  have : m.thirds i j = m.thirds j i := by
    unfold MapData.thirds
    congr 1
    funext t
    rw [Bool.and_comm (MapData.triHas t i), thirdOf_comm]
  unfold MapData.endPair
  rw [this]

theorem isReal_comm (a b c : Nat) : m.isReal a b c = m.isReal a c b := by
  unfold MapData.isReal
  congr 1
  funext t
  rw [Bool.and_assoc, Bool.and_comm (MapData.triHas t b), ← Bool.and_assoc]

theorem mem_faces {v : Nat} : v ∈ m.faces ↔ m.IsFace v := by
  simp only [MapData.faces, List.mem_range'_1, MapData.IsFace]
  omega

theorem faces_pairwise : m.faces.Pairwise (· < ·) := List.pairwise_lt_range' (s := 1) (n := m.n)

theorem cutPoint_spec (hn : 2 ≤ m.n) (b : Nat) : m.IsFace (m.cutPoint b) ∧ m.cutPoint b ≠ b := by
  unfold MapData.cutPoint
  generalize hL : m.faces.filter (· != b) = L
  cases L with
  | nil =>
    exfalso
    have h1 : (if b = 1 then 2 else 1) ∈ m.faces.filter (· != b) := by
      rw [List.mem_filter, mem_faces]
      constructor
      · unfold MapData.IsFace; split <;> omega
      · split <;> simp <;> omega
    rw [hL] at h1
    simp at h1
  | cons c L =>
    have : c ∈ m.faces.filter (· != b) := by rw [hL]; exact List.mem_cons_self ..
    rw [List.mem_filter, mem_faces] at this
    simpa using this

theorem linkCycle_go_head (f : Nat) :
    ∀ (k : Nat) (acc : List Nat), acc ≠ [] →
      (MapData.linkCycle.go m f k acc).head? = acc.getLast?
  | 0, acc, _ => by simp [MapData.linkCycle.go, List.head?_reverse]
  | k + 1, acc, h => by
    unfold MapData.linkCycle.go
    split
    · rename_i last prev rest
      rw [linkCycle_go_head f k _ (List.cons_ne_nil _ _)]
      simp
    · simp [List.head?_reverse]

theorem linkStart_eq (f : Nat) : m.linkStart f = m.cutPoint f := by
  unfold MapData.linkStart MapData.linkCycle
  dsimp only
  rw [List.headD_eq_head?_getD, linkCycle_go_head m f _ _ (List.cons_ne_nil _ _)]
  simp

theorem mem_pairs {α : Type} {R : α → α → Prop} :
    ∀ {l : List α} {a b : α}, (a, b) ∈ pairs l → l.Pairwise R → a ∈ l ∧ b ∈ l ∧ R a b
  | [], _, _, h, _ => by simp [pairs] at h
  | c :: l, a, b, h, hp => by
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rw [List.pairwise_cons] at hp
    rcases h with ⟨d, hd, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd, hp.1 _ hd⟩
    · obtain ⟨h1, h2, h3⟩ := mem_pairs h hp.2
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

theorem mem_triples3 {α : Type} {R : α → α → Prop} :
    ∀ {l : List α} {a b c : α}, (a, b, c) ∈ triples3 l → l.Pairwise R →
      a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ R a b ∧ R b c
  | [], _, _, _, h, _ => by simp [triples3] at h
  | d :: l, a, b, c, h, hp => by
    simp only [triples3, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rw [List.pairwise_cons] at hp
    rcases h with ⟨⟨e, g⟩, hd, rfl, rfl, rfl⟩ | h
    · obtain ⟨h1, h2, h3⟩ := mem_pairs hd hp.2
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2,
        hp.1 _ h1, h3⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_triples3 h hp.2
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3,
        h4, h5⟩

theorem mem_insertLex (t u : Nat × Nat × Nat) :
    ∀ l : List (Nat × Nat × Nat), u ∈ Layers.insertLex t l ↔ u = t ∨ u ∈ l
  | [] => by simp [Layers.insertLex]
  | v :: l => by
    unfold Layers.insertLex
    split
    · simp
    · simp only [List.mem_cons, mem_insertLex t u l]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem mem_sortTriples (u : Nat × Nat × Nat) :
    ∀ l : List (Nat × Nat × Nat), u ∈ Layers.sortTriples l ↔ u ∈ l
  | [] => by simp [Layers.sortTriples]
  | t :: l => by simp [Layers.sortTriples, mem_insertLex, mem_sortTriples u l]

/-! ## Order bits under reversal, and `OnB` -/

theorem ord_swap_kl (i j k l : Nat) (h : k ≠ l) : Spec.ord x i j l k = !Spec.ord x i j k l := by
  unfold Spec.ord
  by_cases h1 : j < i <;> by_cases h2 : l < k <;> simp [h1, h2] <;>
    first | omega | (have : k < l := by omega
                     simp [this])

theorem ord_swap_ij (i j k l : Nat) (h : i ≠ j) : Spec.ord x j i k l = !Spec.ord x i j k l := by
  unfold Spec.ord
  by_cases h1 : j < i
  · have : ¬ i < j := by omega
    simp [h1, this]
    split <;> simp
  · have : i < j := by omega
    simp [h1, this]
    split <;> simp

/-- The `OnB` variable (keyed on the sorted pair, Python form) has the value of the article's
`OnB(i,j;u)` when `i ≠ j` and `u ∉ Ends(i,j)`. -/
theorem onb_canonical (i j u : Nat) (hij : i ≠ j) (h0 : u ≠ (m.endPair i j).1)
    (h1 : u ≠ (m.endPair i j).2) :
    roleVal x s m (.onb (min i j) (max i j) u) = Spec.onb x m i j u := by
  simp only [roleVal, Spec.onb, Bool.xor_false]
  by_cases hlt : i < j
  · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega),
      ord_swap_kl x i j _ u (Ne.symm h0), ord_swap_kl x i j _ u (Ne.symm h1)]
    simp
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), endPair_comm m j i,
      ord_swap_ij x i j _ _ hij, ord_swap_ij x i j _ _ hij,
      ord_swap_kl x i j _ u (Ne.symm h0), ord_swap_kl x i j _ u (Ne.symm h1)]
    simp

/-! ## The layers -/

section layers

variable {x s m}

theorem brackets_good (st : St) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.brackets m st) :=
  foldl_good _ _ _ st hg fun st _ _ hg => (bracketVar_ok st _ _ _ _ hg).good

theorem layerS_good (st : St) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.layerS m st) :=
  foldl_good _ _ _ st hg fun st _ _ hg =>
    foldl_good _ _ _ st hg fun st _ _ hg => (orderVar_ok st _ _ _ _ hg).good

/-- A clause `[-a, -b, c]` (and its mirror) from the values of its literals. -/
theorem trans_clauses (st : St) (a b c : Int) (A B C : Bool)
    (hg : Good x s (roleVal x s m) st) (va : Valid st a) (vb : Valid st b) (vc : Valid st c)
    (xa : litValue (σ x s st) a = A) (xb : litValue (σ x s st) b = B)
    (xc : litValue (σ x s st) c = C)
    (h : (A = true → B = true → C = true) ∧ (A = false → B = false → C = false)) :
    Good x s (roleVal x s m) ((st.addClause [-a, -b, c]).addClause [a, b, -c]) := by
  have na := va.neg
  have nb := vb.neg
  have nc := vc.neg
  have h1 := addClause_ok x s st [-a, -b, c] hg (by valid_tac) (by
    cases A <;> cases B
    · exact ⟨-a, by simp, by rw [litValue_neg _ va.1, xa]; rfl⟩
    · exact ⟨-a, by simp, by rw [litValue_neg _ va.1, xa]; rfl⟩
    · exact ⟨-b, by simp, by rw [litValue_neg _ vb.1, xb]; rfl⟩
    · exact ⟨c, by simp, by rw [xc]; exact h.1 rfl rfl⟩)
  have va' := h1.ext.valid va
  have vb' := h1.ext.valid vb
  have nc' := h1.ext.valid nc
  have h2 := addClause_ok x s _ [a, b, -c] h1.good (by valid_tac) (by
    cases A <;> cases B
    · refine ⟨-c, by simp, ?_⟩
      rw [h1.ext.lit x s nc, litValue_neg _ vc.1, xc, h.2 rfl rfl]; rfl
    · exact ⟨b, by simp, by rw [h1.ext.lit x s vb, xb]⟩
    · exact ⟨a, by simp, by rw [h1.ext.lit x s va, xa]⟩
    · exact ⟨a, by simp, by rw [h1.ext.lit x s va, xa]⟩)
  exact h2.good

theorem layerH_good {φ : Nat} (hS : Spec m φ x s) (st : St) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.layerH m st) := by
  refine foldl_good _ _ _ st hg fun st ij hij hg => ?_
  obtain ⟨hi, hj, hlt⟩ := mem_pairs (R := (· < ·)) hij (faces_pairwise m)
  have hlt : ij.1 < ij.2 := hlt
  rw [mem_faces] at hi hj
  refine foldl_good _ _ _ st hg fun st t ht hg => ?_
  have hp : (Layers.rest2 m ij.1 ij.2).Pairwise (· < ·) := (faces_pairwise m).filter _
  obtain ⟨hk, hl, hq, hkl, hlq⟩ := mem_triples3 (R := (· < ·)) ht hp
  have hkl : t.1 < t.2.1 := hkl
  have hlq : t.2.1 < t.2.2 := hlq
  simp only [Layers.rest2, List.mem_filter, mem_faces, Bool.and_eq_true, bne_iff_ne] at hk hl hq
  unfold Layers.hClauses
  dsimp only
  have h1 := orderLit_ok (m := m) st ij.1 ij.2 t.1 t.2.1 hg
  generalize st.orderLit ij.1 ij.2 t.1 t.2.1 = r1 at h1 ⊢
  have h2 := orderLit_ok (m := m) r1.2 ij.1 ij.2 t.2.1 t.2.2 h1.good
  generalize r1.2.orderLit ij.1 ij.2 t.2.1 t.2.2 = r2 at h2 ⊢
  have h3 := orderLit_ok (m := m) r2.2 ij.1 ij.2 t.1 t.2.2 h2.good
  generalize r2.2.orderLit ij.1 ij.2 t.1 t.2.2 = r3 at h3 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  refine trans_clauses _ _ _ _ _ _ _ h3.good va1 va2 h3.valid xa1 xa2 h3.value ?_
  have hlt' : ¬ ij.2 < ij.1 := by omega
  simp only [Spec.ord, hlt', ite_false, show ¬ t.2.1 < t.1 by omega,
    show ¬ t.2.2 < t.2.1 by omega, show ¬ t.2.2 < t.1 by omega]
  exact hS.H _ _ _ _ _ hi hj hk.1 hl.1 hq.1 hlt hkl hlq hk.2.1 hk.2.2 hl.2.1 hl.2.2 hq.2.1 hq.2.2

theorem mem_cutOthers (b u : Nat) (hu : u ∈ Layers.cutOthers m b) :
    m.IsFace u ∧ u ≠ b ∧ u ≠ m.cutPoint b := by
  unfold Layers.cutOthers at hu
  unfold MapData.cutPoint
  have hf : u ∈ m.faces.filter (· != b) := List.mem_of_mem_tail hu
  have hnd : (m.faces.filter (· != b)).Nodup :=
    (List.nodup_range' (s := 1) (n := m.n)).filter _
  rw [List.mem_filter, mem_faces] at hf
  generalize m.faces.filter (· != b) = L at hu hnd
  cases L with
  | nil => simp at hu
  | cons c L =>
    simp only [List.tail_cons] at hu
    rw [List.nodup_cons] at hnd
    refine ⟨hf.1, by simpa using hf.2, ?_⟩
    simp only [List.headD_cons]
    rintro rfl
    exact hnd.1 hu

theorem layerA_good {φ : Nat} (hS : Spec m φ x s) (st : St)
    (hg : Good x s (roleVal x s m) st) : Good x s (roleVal x s m) (Layers.layerA m st) := by
  refine foldl_good _ _ _ st hg fun st b hb hg => ?_
  rw [mem_faces] at hb
  dsimp only
  have hp : (Layers.cutOthers m b).Pairwise (· < ·) := ((faces_pairwise m).filter _).tail
  have hg1 := foldl_good (Good x s (roleVal x s m)) _ (pairs (Layers.cutOthers m b)) st hg
    fun st xy _ hg => (cutVar_ok st b xy.1 xy.2 hg).good
  refine foldl_good _ _ _ _ hg1 fun st t ht hg => ?_
  obtain ⟨hu, hv, hw, huv, hvw⟩ := mem_triples3 (R := (· < ·)) ht hp
  have huv : t.1 < t.2.1 := huv
  have hvw : t.2.1 < t.2.2 := hvw
  obtain ⟨hu, hu1, hu2⟩ := mem_cutOthers b _ hu
  obtain ⟨hv, hv1, hv2⟩ := mem_cutOthers b _ hv
  obtain ⟨hw, hw1, hw2⟩ := mem_cutOthers b _ hw
  unfold Layers.aClauses
  dsimp only
  have h1 := cutVar_ok (m := m) st b t.1 t.2.1 hg
  generalize st.cutVar b (m.cutPoint b) t.1 t.2.1 = r1 at h1 ⊢
  have h2 := cutVar_ok (m := m) r1.2 b t.2.1 t.2.2 h1.good
  generalize r1.2.cutVar b (m.cutPoint b) t.2.1 t.2.2 = r2 at h2 ⊢
  have h3 := cutVar_ok (m := m) r2.2 b t.1 t.2.2 h2.good
  generalize r2.2.cutVar b (m.cutPoint b) t.1 t.2.2 = r3 at h3 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  exact trans_clauses _ _ _ _ _ _ _ h3.good va1 va2 h3.valid xa1 xa2 h3.value
    (hS.A _ _ _ _ hb hu hv hw huv hvw hu1 hv1 hw1 hu2 hv2 hw2)

/-- In a well-formed map, a face `u ∉ Ends(i,j)` exactly when `{i,j,u}` is not a vertex. -/
theorem not_end_of_not_real (hm : m.WellFormed) {i j u : Nat} (hi : m.IsFace i)
    (hj : m.IsFace j) (hu : m.IsFace u) (hij : i ≠ j) (hui : u ≠ i) (huj : u ≠ j)
    (h : m.isReal i j u = false) : u ≠ (m.endPair i j).1 ∧ u ≠ (m.endPair i j).2 := by
  have := hm.ends i j u hi hj hu hij hui huj
  rw [h] at this
  constructor <;> intro he <;> simp [he] at this

theorem layerB_good {φ : Nat} (hS : Spec m φ x s) (hm : m.WellFormed) (st : St)
    (hg : Good x s (roleVal x s m) st) : Good x s (roleVal x s m) (Layers.layerB m st) := by
  refine foldl_good _ _ _ st hg fun st f hf hg => ?_
  rw [mem_faces] at hf
  have hp : (Layers.rest1 m f).Pairwise (· < ·) := (faces_pairwise m).filter _
  refine foldl_good _ _ _ st hg fun st ab hab hg => ?_
  obtain ⟨ha, hb, hlt⟩ := mem_pairs (R := (· < ·)) hab hp
  have hlt : ab.1 < ab.2 := hlt
  simp only [Layers.rest1, List.mem_filter, mem_faces, bne_iff_ne] at ha hb
  unfold Layers.bClause
  split
  · exact hg
  rename_i hr
  have hr : m.isReal f ab.1 ab.2 = false := by simpa using hr
  have hr' : m.isReal f ab.2 ab.1 = false := by rw [isReal_comm]; exact hr
  dsimp only
  have h1 := boundaryBit_ok (m := m) st f ab.1 ab.2 hg
  generalize St.boundaryBit m st f ab.1 ab.2 = r1 at h1 ⊢
  have h2 := boundaryBit_ok (m := m) r1.2 f ab.2 ab.1 h1.good
  generalize St.boundaryBit m r1.2 f ab.2 ab.1 = r2 at h2 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s h2.ext
  have n1 := va1.neg
  have n2 := h2.valid.neg
  have e1 := not_end_of_not_real hm hf ha.1 hb.1 (Ne.symm ha.2) hb.2 (by omega) hr
  have e2 := not_end_of_not_real hm hf hb.1 ha.1 (Ne.symm hb.2) ha.2 (by omega) hr'
  rw [onb_canonical x s m _ _ _ (Ne.symm ha.2) e1.1 e1.2] at xa1
  have xa2 := h2.value
  rw [onb_canonical x s m _ _ _ (Ne.symm hb.2) e2.1 e2.2] at xa2
  have hB := hS.B _ _ _ hf ha.1 hb.1 ha.2 hb.2 hlt hr
  refine (addClause_ok x s _ _ h2.good (by valid_tac) ?_).good
  cases hq : Spec.onb x m f ab.1 ab.2
  · exact ⟨-r1.1, by simp, by rw [litValue_neg _ va1.1, xa1, hq]; rfl⟩
  · refine ⟨-r2.1, by simp, ?_⟩
    rw [litValue_neg _ h2.valid.1, xa2]
    cases hq' : Spec.onb x m f ab.2 ab.1
    · rfl
    · exact absurd ⟨hq, hq'⟩ hB

/-- The clause `[-a, -b]` holds when not both literals are true. -/
theorem nand_eval (τ : Assignment) (a b : Int) (va : a ≠ 0) (vb : b ≠ 0)
    (h : ¬ (litValue τ a = true ∧ litValue τ b = true)) : Clause.Eval τ [-a, -b] := by
  cases hq : litValue τ a
  · exact ⟨-a, by simp, by rw [litValue_neg _ va, hq]; rfl⟩
  · refine ⟨-b, by simp, ?_⟩
    rw [litValue_neg _ vb]
    cases hq' : litValue τ b
    · rfl
    · exact absurd ⟨hq, hq'⟩ h

theorem vertexClauses_good {φ : Nat} (hS : Spec m φ x s) (st : St) (f g h : Nat)
    (hv : (f, g, h) ∈ m.triples) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.vertexClauses m st f g h) := by
  unfold Layers.vertexClauses
  dsimp only
  have h1 := cornerLit_ok (m := m) st f g h hg
  generalize St.cornerLit m st f g h = r1 at h1 ⊢
  have h2 := cornerLit_ok (m := m) r1.2 g f h h1.good
  generalize St.cornerLit m r1.2 g f h = r2 at h2 ⊢
  have h3 := cornerLit_ok (m := m) r2.2 h f g h2.good
  generalize St.cornerLit m r2.2 h f g = r3 at h3 ⊢
  obtain ⟨va1, xa1⟩ := h1.at x s (h2.ext.trans h3.ext)
  obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
  have va3 := h3.valid
  have xa3 := h3.value
  obtain ⟨c12, c13, c23⟩ := hS.vertex f g h hv
  have n1 := va1.neg
  have n2 := va2.neg
  have n3 := va3.neg
  have k1 := addClause_ok x s _ [-r1.1, -r2.1] h3.good (by valid_tac)
    (nand_eval _ _ _ va1.1 va2.1 (by rw [xa1, xa2]; exact c12))
  have n1' := k1.ext.valid n1
  have n3' := k1.ext.valid n3
  have k2 := addClause_ok x s _ [-r1.1, -r3.1] k1.good (by valid_tac)
    (nand_eval _ _ _ va1.1 va3.1
      (by rw [k1.ext.lit x s va1, k1.ext.lit x s va3, xa1, xa3]; exact c13))
  have e12 := k1.ext.trans k2.ext
  have n2' := e12.valid n2
  have n3'' := e12.valid n3
  have k3 := addClause_ok x s _ [-r2.1, -r3.1] k2.good (by valid_tac)
    (nand_eval _ _ _ va2.1 va3.1 (by rw [e12.lit x s va2, e12.lit x s va3, xa2, xa3]; exact c23))
  exact k3.good

/-- The literal `g = linkStart f` is a face other than `f`. -/
theorem linkStart_spec (hm : m.WellFormed) (f : Nat) :
    m.IsFace (m.linkStart f) ∧ m.linkStart f ≠ f := by
  rw [linkStart_eq]
  exact cutPoint_spec m hm.two_le f

/-- The fold of the orientation equation, step by step. -/
def rhsFold (f g z0 z1 : Nat) (vs : List Nat) (A : Bool) : Bool :=
  vs.foldl (fun acc v =>
    if v = f ∨ v = g ∨ v = z0 ∨ v = z1 then acc else acc ^^ Spec.parityTerm x m f g z0 z1 v) A

theorem orientProducts_ok (hm : m.WellFormed) (f : Nat) (hf : m.IsFace f) (edge : Int) :
    ∀ (vs : List Nat) (st : St) (acc : List Int) (A : Bool),
    Good x s (roleVal x s m) st → Valid st edge →
    litValue (σ x s st) edge =
      Spec.ord x f (m.linkStart f) (m.endPair f (m.linkStart f)).2
        (m.endPair f (m.linkStart f)).1 →
    (∀ a ∈ acc, Valid st a) → xorVal (σ x s st) acc = A → (∀ v ∈ vs, m.IsFace v) →
    let r := Layers.orientProducts m f (m.linkStart f) (m.endPair f (m.linkStart f)).1
      (m.endPair f (m.linkStart f)).2 edge vs st acc
    Good x s (roleVal x s m) r.2 ∧ Ext st r.2 ∧ (∀ a ∈ r.1, Valid r.2 a) ∧
      xorVal (σ x s r.2) r.1 = rhsFold (x := x) (m := m) f (m.linkStart f)
        (m.endPair f (m.linkStart f)).1 (m.endPair f (m.linkStart f)).2 vs A
  | [], st, acc, A, hg, _, _, hacc, hx, _ => ⟨hg, Ext.refl st, hacc, hx⟩
  | v :: vs, st, acc, A, hg, hve, hxe, hacc, hx, hvs => by
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, m.IsFace w := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    obtain ⟨hgf, hgf'⟩ := linkStart_spec (m := m) hm f
    generalize hgdef : m.linkStart f = g at hgf hgf' hxe ⊢
    generalize hz : m.endPair f g = z at hxe ⊢
    dsimp only
    unfold Layers.orientProducts rhsFold
    simp only [List.foldl_cons]
    split
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hc
      rw [ite_eq_left hc]
      have := orientProducts_ok hm f hf edge vs st acc A hg hve (by rw [hgdef, hz]; exact hxe)
        hacc hx hvs'
      rw [hgdef, hz] at this
      exact this
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, and_assoc] at hc
      rw [ite_eq_right (by simp only [not_or]; exact hc)]
      obtain ⟨hvf, hvg, hv0, hv1⟩ := hc
      have h1 := orderLit_ok (m := m) st f g z.2 v hg
      generalize st.orderLit f g z.2 v = r1 at h1 ⊢
      have ve1 := h1.ext.valid hve
      have xe1 : litValue (σ x s r1.2) edge = _ := (h1.ext.lit x s hve).trans hxe
      have h2 := defineXor_ok x s r1.2 [edge, r1.1] h1.good (by have := h1.valid; valid_tac)
      generalize r1.2.defineXor [edge, r1.1] = r2 at h2 ⊢
      have h3 := boundaryBit_ok (m := m) r2.2 f v g h2.good
      generalize St.boundaryBit m r2.2 f v g = r3 at h3 ⊢
      obtain ⟨va2, xa2⟩ := h2.at x s h3.ext
      have va3 := h3.valid
      have h4 := defineAnd_ok x s r3.2 r3.1 r2.1 h3.good va3 va2
      generalize r3.2.defineAnd r3.1 r2.1 = r4 at h4 ⊢
      have e14 := h1.ext.trans (h2.ext.trans (h3.ext.trans h4.ext))
      -- the WellFormed facts for `OnB(f,v;g)`
      have hgv : m.isReal f v g = false := by
        cases hq : m.isReal f v g
        · rfl
        · exfalso
          rw [isReal_comm] at hq
          have := (hm.ends f g v hf hgf hv (Ne.symm hgf') hvf hvg).mp hq
          rw [hz] at this
          rcases this with h | h
          · exact hv0 h
          · exact hv1 h
      have e := not_end_of_not_real hm hf hv hgf (Ne.symm hvf) hgf' (Ne.symm hvg) hgv
      have hacc' : ∀ a ∈ acc ++ [r4.1], Valid r4.2 a := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact e14.valid (hacc a ha)
        · simp only [List.mem_singleton] at ha; subst ha; exact h4.valid
      have hx' : xorVal (σ x s r4.2) (acc ++ [r4.1]) =
          (A ^^ Spec.parityTerm x m f g z.1 z.2 v) := by
        rw [xorVal_append, e14.xorVal x s hacc, hx, xorVal]
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
        rw [h4.value, h3.value, xa2,
          onb_canonical x s m _ _ _ (Ne.symm hvf) e.1 e.2]
        simp only [xorVal, List.foldr_cons, List.foldr_nil, Bool.xor_false, xe1, h1.value,
          Spec.parityTerm]
      have := orientProducts_ok hm f hf edge vs r4.2 (acc ++ [r4.1]) _ h4.good
        (e14.valid hve) (by rw [e14.lit x s hve, hxe, hgdef, hz]) hacc' hx' hvs'
      rw [hgdef, hz] at this
      exact ⟨this.1, e14.trans this.2.1, this.2.2⟩

theorem orientation_good {φ : Nat} (hS : Spec m φ x s) (hm : m.WellFormed) (st : St) (f : Nat)
    (hf : m.IsFace f) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.orientation m st f) := by
  unfold Layers.orientation
  dsimp only
  have h1 := orderLit_ok (m := m) st f (m.linkStart f) (m.endPair f (m.linkStart f)).2
    (m.endPair f (m.linkStart f)).1 hg
  generalize st.orderLit f (m.linkStart f) (m.endPair f (m.linkStart f)).2
    (m.endPair f (m.linkStart f)).1 = r1 at h1 ⊢
  have h2 := orientProducts_ok hm f hf r1.1 m.faces r1.2 [] false h1.good h1.valid h1.value
    (by simp) rfl (fun v hv => (mem_faces m).mp hv)
  dsimp only at h2
  generalize Layers.orientProducts m f (m.linkStart f) (m.endPair f (m.linkStart f)).1
    (m.endPair f (m.linkStart f)).2 r1.1 m.faces r1.2 [] = r2 at h2 ⊢
  obtain ⟨g2, e2, v2, x2⟩ := h2
  have h3 := cornerLit_ok (m := m) r2.2 f (m.linkStart f) (m.endPair f (m.linkStart f)).2 g2
  generalize St.cornerLit m r2.2 f (m.linkStart f) (m.endPair f (m.linkStart f)).2 = r3 at h3 ⊢
  have hv : ∀ a ∈ r2.1 ++ [r3.1], Valid r3.2 a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h3.ext.valid (v2 a ha)
    · simp only [List.mem_singleton] at ha; subst ha; exact h3.valid
  refine (assertXor_ok x s r3.2 _ false h3.good hv ?_).good
  rw [xorVal_append, h3.ext.xorVal x s v2, x2]
  simp only [xorVal, List.foldr_cons, List.foldr_nil, Bool.xor_false, h3.value]
  rw [hS.orientation f hf]
  simp [rhsFold, Spec.orientRhs]

theorem layerI_good {φ : Nat} (hS : Spec m φ x s) (hm : m.WellFormed) (st : St)
    (hg : Good x s (roleVal x s m) st) : Good x s (roleVal x s m) (Layers.layerI m st) := by
  unfold Layers.layerI
  dsimp only
  refine foldl_good _ _ _ _ ?_ fun st f hf hg =>
    orientation_good hS hm st f ((mem_faces m).mp hf) hg
  refine foldl_good _ _ _ _ ?_ fun st t ht hg =>
    vertexClauses_good hS st t.1 t.2.1 t.2.2 ((mem_sortTriples t m.triples).mp ht) hg
  refine foldl_good _ _ _ st hg fun st f _ hg => ?_
  exact foldl_good _ _ _ st hg fun st ab _ hg => (cornerLit_ok st f ab.1 ab.2 hg).good

theorem gauge_good {φ : Nat} (hS : Spec m φ x s) (st : St) (hg : Good x s (roleVal x s m) st) :
    Good x s (roleVal x s m) (Layers.gauge m φ st) := by
  refine foldl_good _ _ _ st hg fun st S hS' hg => ?_
  dsimp only
  have h := bracketVar_ok (m := m) st S.1 S.2.1 S.2.2.1 S.2.2.2 hg
  have n := h.valid.neg
  refine (addClause_ok x s _ _ h.good (by valid_tac)
    ⟨-(st.bracketVar S.1 S.2.1 S.2.2.1 S.2.2.2).1, by simp, ?_⟩).good
  rw [litValue_neg _ h.valid.1, h.value, hS.gauge S hS']
  rfl

end layers

end Sound

open Sound in
/-- **Soundness of the encoder.** If the bracket bits `x` and the face orientation bits `s`
satisfy the specification of the formula, then the formula is satisfiable: every variable
takes the value of its definition (`Sound.σ`), and every clause holds. Generic in the map;
it uses only `MapData.WellFormed`. -/
theorem formula_satisfiable_of_spec (m : MapData) (hm : m.WellFormed) (gaugeFace : Nat)
    (x : BracketBits) (s : Nat → Bool) (h : Spec m gaugeFace x s) :
    (formula m gaugeFace).Satisfiable := by
  have hg : Good x s (roleVal x s m) (formulaState m gaugeFace) := by
    unfold formulaState
    exact gauge_good h _ <| layerI_good h hm _ <| layerB_good h hm _ <| layerA_good h _ <|
      layerH_good h _ <| layerS_good _ <| brackets_good _ <| good_empty x s _
  exact ⟨σ x s (formulaState m gaugeFace), fun c hc => (hg.clauses c hc).2⟩

end K12.Encode
