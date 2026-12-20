import K12.Cases.Sound
import K12.Compute.Cases.Top

/-!
# The case list (paper thm:59)

The kernel-checked certificate (`K12.Cases.Shards.topOk` with the shards
`K12.Cases.Shards.shardOk`) and the soundness of the checker (`K12.Cases.check_sound`) give
`SoundAt init`; with the minimal framing (`NeighbourlyMap.exists_minimal`, lem:framing) every
orientable neighbourly map on twelve labels is a relabelling of one of the 59 maps.
-/

namespace K12.Cases

/-- Every map with a minimal framed orientation is one of the 59 (the certificate). -/
theorem init_sound : SoundAt init := by
  have hsh : ∀ j t, Shards.topSh j t = true → SoundAt t := by
    intro j t h
    simp only [Shards.topSh, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨c, hc⟩ := Shards.shardOk j h.1
    rw [h.2] at hc
    exact check_sound noShards_sound 40 t c hc
  exact check_sound hsh 40 init Shards.topCert Shards.topOk

/-- **The case list** (paper: thm:59), with the release's maps decoded by `dec`. -/
theorem caseGoal_of_orientable (T : NeighbourlyMap 12) (hT : T.Orientable) : CaseGoal T := by
  obtain ⟨π, O, hO, hF, hmin⟩ := T.exists_minimal hT
  obtain ⟨k, π', h⟩ := init_sound _ O hO hmin (agrees_init hO hF)
  rw [NeighbourlyMap.relabel_relabel] at h
  exact ⟨k, π' * π, h⟩

end K12.Cases
