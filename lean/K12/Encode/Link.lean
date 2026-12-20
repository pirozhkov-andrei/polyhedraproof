import K12.Encode.WellFormed

/-!
# Link-cycle facts for the 59 maps

`MapData.LinkOk` states what the encoder's link-cycle conventions mean on a neighbourly map:
for every face `f`, `linkCycle f` lists each other face exactly once (`n - 1` of them), its
cyclically consecutive pairs `(a, b)` are the real vertices `{f, a, b}` and satisfy
`linkSucc f a = some b`, and `cornerPair f a b` of a real vertex `{f,a,b}` is one of these
pairs whichever order `a, b` are given in. `linkOkB` is a Boolean check of the same facts,
`linkOk_of_linkOkB` its soundness, and `maps59_linkOk` runs it on the 59 maps in the kernel.
-/

namespace K12.Encode

namespace MapData

/-- The successor of `a` in the cyclic list `c` (the body of `linkSucc`). -/
def succIn (c : List Nat) (a : Nat) : Option Nat :=
  match c.idxOf? a with
  | some i => c[(i + 1) % c.length]?
  | none => none

theorem linkSucc_eq (m : MapData) (f a : Nat) : m.linkSucc f a = succIn (m.linkCycle f) a := rfl

/-- The pair `(a, b)` in the direction of the cyclic list `c` (the body of `cornerPair`). -/
def pairIn (c : List Nat) (a b : Nat) : Nat × Nat :=
  if succIn c a == some b then (a, b) else (b, a)

theorem cornerPair_eq (m : MapData) (f a b : Nat) :
    m.cornerPair f a b = pairIn (m.linkCycle f) a b := rfl

/-- The two entries of a vertex `t` other than `f` (`t` is assumed to contain `f`). -/
def others (t : Nat × Nat × Nat) (f : Nat) : Nat × Nat :=
  if t.1 == f then (t.2.1, t.2.2) else if t.2.1 == f then (t.1, t.2.2) else (t.1, t.2.1)

/-- The corner `p` of a vertex lies in the cyclic list `c`, whichever order it is given in. -/
def cornerOkB (c : List Nat) (p : Nat × Nat) : Bool :=
  (Layers.cyclicPairs c).contains (pairIn c p.1 p.2) && pairIn c p.1 p.2 == pairIn c p.2 p.1

/-- The checks for one face `f` with link list `c`. -/
def linkFaceOkB (m : MapData) (f : Nat) (c : List Nat) : Bool :=
  decide c.Nodup && c.length == m.n - 1 &&
  c.all (fun u => Nat.ble 1 u && Nat.ble u m.n) &&
  m.faces.all (fun u => u == f || c.contains u) && !c.contains f &&
  (Layers.cyclicPairs c).all (fun p => m.isReal f p.1 p.2 && succIn c p.1 == some p.2) &&
  m.triples.all (fun t => !triHas t f || cornerOkB c (others t f))

/-- The link-cycle checks for every face. -/
def linkOkB (m : MapData) : Bool := m.faces.all fun f => m.linkFaceOkB f (m.linkCycle f)

/-- The link cycles of the encoder are the links of the map (paper def:map, (M2)), with the
conventions of `linkSucc` and `cornerPair`. -/
structure LinkOk (m : MapData) : Prop where
  nodup : ∀ f, m.IsFace f → (m.linkCycle f).Nodup
  length : ∀ f, m.IsFace f → (m.linkCycle f).length = m.n - 1
  mem : ∀ f u, m.IsFace f → (u ∈ m.linkCycle f ↔ m.IsFace u ∧ u ≠ f)
  pair : ∀ f a b, m.IsFace f → (a, b) ∈ Layers.cyclicPairs (m.linkCycle f) →
    m.isReal f a b = true ∧ m.linkSucc f a = some b
  corner : ∀ f a b, m.IsFace f → m.IsFace a → m.IsFace b → a ≠ b → a ≠ f → b ≠ f →
    m.isReal f a b = true →
    m.cornerPair f a b ∈ Layers.cyclicPairs (m.linkCycle f) ∧
      m.cornerPair f b a = m.cornerPair f a b

theorem others_cases (t : Nat × Nat × Nat) (f a b : Nat)
    (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) (hf : triHas t f = true)
    (ha : triHas t a = true) (hb : triHas t b = true) (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f) :
    others t f = (a, b) ∨ others t f = (b, a) := by
  obtain ⟨p, q, r⟩ := t
  simp only [triHas, others, Bool.or_eq_true, beq_iff_eq] at hf ha hb hd ⊢
  split <;> (try split) <;> simp only [Prod.mk.injEq] <;> omega

/-- `linkOkB`, together with the structural check `wellFormedB`, gives `LinkOk`. -/
theorem linkOk_of_linkOkB (m : MapData) (hw : m.wellFormedB = true) (h : m.linkOkB = true) :
    m.LinkOk := by
  have ht : ∀ t ∈ m.triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t htm
    simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.1.2 t htm
    simp only [tripleOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    omega
  have hf : ∀ f, m.IsFace f → m.linkFaceOkB f (m.linkCycle f) = true := fun f hf =>
    List.all_eq_true.mp h f ((Sound.mem_faces m).mpr hf)
  have key : ∀ f, m.IsFace f → _ := fun f hf' => by
    have := hf f hf'
    simp only [linkFaceOkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true',
      List.contains_iff_mem] at this
    exact this
  refine ⟨fun f hf' => (key f hf').1.1.1.1.1.1, fun f hf' => (key f hf').1.1.1.1.1.2,
    fun f u hf' => ?_, fun f a b hf' hp => ?_, fun f a b hf' ha hb hab haf hbf hr => ?_⟩
  · obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hfaces⟩, hall⟩, hnot⟩, _⟩, _⟩ := key f hf'
    constructor
    · intro hu
      have := hfaces u hu
      refine ⟨⟨this.1, this.2⟩, ?_⟩
      rintro rfl
      simp_all
    · rintro ⟨hu, hne⟩
      rcases hall u ((Sound.mem_faces m).mpr hu) with h | h
      · exact absurd h hne
      · exact h
  · have := (key f hf').1.2 (a, b) hp
    simpa [linkSucc_eq] using this
  · obtain ⟨t, htm, h1, h2, h3⟩ := (isReal_iff m f a b).mp hr
    have := (key f hf').2 t htm
    simp only [h1, Bool.true_eq_false, false_or, cornerOkB, Bool.and_eq_true,
      List.contains_iff_mem, beq_iff_eq] at this
    rw [cornerPair_eq, cornerPair_eq]
    rcases others_cases t f a b (ht t htm) h1 h2 h3 hab haf hbf with he | he <;>
      simp only [he] at this
    · exact ⟨this.1, this.2.symm⟩
    · exact ⟨this.2 ▸ this.1, this.2⟩

end MapData

/-- Link-cycle symmetry of corner bits: on a map with `LinkOk`, `refl(f;a,b)` does not depend on
the order of `a, b` for a real vertex `{f,a,b}`. -/
theorem Spec.refl_comm {m : MapData} (h : m.LinkOk) (x : BracketBits) (s : Nat → Bool)
    {f a b : Nat} (hf : m.IsFace f) (ha : m.IsFace a) (hb : m.IsFace b) (hab : a ≠ b)
    (haf : a ≠ f) (hbf : b ≠ f) (hr : m.isReal f a b = true) :
    Spec.refl x s m f b a = Spec.refl x s m f a b := by
  unfold Spec.refl
  rw [(h.corner f a b hf ha hb hab haf hbf hr).2]

end K12.Encode
