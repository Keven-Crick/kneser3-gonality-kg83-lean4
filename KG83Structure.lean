import KG83Trees

namespace Kneser3.KG83

private theorem memCount (x : TripleV 8) :
    tot (List.finRange 8) (fun i => bit (has1 x i)) = 3 := by
  let a := x.val.1
  let b := x.val.2.1
  let c := x.val.2.2
  have hab : a < b := x.property.1
  have hbc : b < c := x.property.2
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have hbc' : b ≠ c := by omega
  have split : tot (List.finRange 8) (fun i => bit (has1 x i)) =
      tot (List.finRange 8) (fun i => (bit (i = a) + bit (i = b)) + bit (i = c)) := by
    apply teq
    intro i
    change bit (i = a ∨ i = b ∨ i = c) = (bit (i = a) + bit (i = b)) + bit (i = c)
    by_cases ha : i = a
    · subst i
      simp [hab', hac']
    · by_cases hb : i = b
      · subst i
        simp [ha, hbc']
      · by_cases hc : i = c
        · subst i; simp [ha, hb]
        · simp [ha, hb, hc]
  rw [split, tadd, tadd,
    single a (List.nodup_finRange 8) (List.mem_finRange a),
    single b (List.nodup_finRange 8) (List.mem_finRange b),
    single c (List.nodup_finRange 8) (List.mem_finRange c)] <;> decide

private theorem disjointMem {x y : TripleV 8} {i : Fin 8}
    (h : (KG3 8).edge x y = true) (hx : has1 x i) (hy : has1 y i) : False := by
  change disj3 x y = true at h
  simp only [disj3, decide_eq_true_eq] at h
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    first | exact h₁ (hx.symm.trans hy) | exact h₂ (hx.symm.trans hy) |
      exact h₃ (hx.symm.trans hy) | exact h₄ (hx.symm.trans hy) |
      exact h₅ (hx.symm.trans hy) | exact h₆ (hx.symm.trans hy) |
      exact h₇ (hx.symm.trans hy) | exact h₈ (hx.symm.trans hy) |
      exact h₉ (hx.symm.trans hy)

private theorem noTriangle (x y z : TripleV 8)
    (hxy : (KG3 8).edge x y = true) (hxz : (KG3 8).edge x z = true)
    (hyz : (KG3 8).edge y z = true) : False := by
  have cap : tot (List.finRange 8)
      (fun i => (bit (has1 x i) + bit (has1 y i)) + bit (has1 z i)) ≤
      tot (List.finRange 8) (fun _ => 1) := by
    apply tle
    intro i
    by_cases hx : has1 x i
    · have hy : ¬ has1 y i := fun hy => disjointMem hxy hx hy
      have hz : ¬ has1 z i := fun hz => disjointMem hxz hx hz
      simp [hx, hy, hz]
    · by_cases hy : has1 y i
      · have hz : ¬ has1 z i := fun hz => disjointMem hyz hy hz
        simp [hx, hy, hz]
      · by_cases hz : has1 z i <;> simp [hx, hy, hz]
  rw [tadd, tadd, memCount x, memCount y, memCount z, tone] at cap
  have hlen : (List.finRange 8).length = 8 := by decide
  omega

private theorem edge_false_of_not_true {e : Bool} (h : e ≠ true) : e = false := by
  cases e
  · rfl
  · exact (h rfl).elim

private theorem edge_ne {a b : TripleV 8} (h : (KG3 8).edge a b = true) :
    a ≠ b := by
  intro heq
  subst b
  rw [(KG3 8).loop a] at h
  cases h

/-- Both endpoints belong to the side and share a graph edge. -/
def sideNeighbor (U : Side (TripleV 8)) (a b : TripleV 8) : Prop :=
  U a ∧ U b ∧ (KG3 8).edge a b = true

/-- Two neighbors of a common vertex have no edge between them. -/
theorem common_neighbor_nonedge {a b c : TripleV 8}
    (hab : (KG3 8).edge a b = true) (hac : (KG3 8).edge a c = true) :
    (KG3 8).edge b c = false :=
  edge_false_of_not_true (noTriangle a b c hab hac)

private theorem four_inside {U : Side (TripleV 8)} {a b c d : TripleV 8}
    (ha : U a) (hb : U b) (hc : U c) (hd : U d) :
    inside (fun x => x = a ∨ x = b ∨ x = c ∨ x = d) U := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The induced graph on a tree-four-free side has no three distinct neighbors
at any vertex, the pointwise maximum-degree-two bound. -/
theorem no_three_side_neighbors {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False)
    {a b c d : TripleV 8}
    (hab : sideNeighbor U a b) (hac : sideNeighbor U a c)
    (had : sideNeighbor U a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  obtain ⟨ha, hb, eab⟩ := hab
  obtain ⟨_, hc, eac⟩ := hac
  obtain ⟨_, hd, ead⟩ := had
  exact hfree _ (claw_four (edge_ne eab) (edge_ne eac) (edge_ne ead)
    hbc hbd hcd eab eac ead
    (common_neighbor_nonedge eab eac) (common_neighbor_nonedge eab ead)
    (common_neighbor_nonedge eac ead)) (four_inside ha hb hc hd)

private theorem path_end_forces_other {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False)
    {a b c d : TripleV 8}
    (ha : U a) (hb : U b) (hc : U c) (hd : U d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (eab : (KG3 8).edge a b = true) (ebc : (KG3 8).edge b c = true)
    (ecd : (KG3 8).edge c d = true)
    (nac : (KG3 8).edge a c = false) : (KG3 8).edge a d = true := by
  have ecb := ((KG3 8).symm c b).trans ebc
  have nbd := common_neighbor_nonedge ecb ecd
  cases h : (KG3 8).edge a d
  · exact (hfree _ (path_four (edge_ne eab) hac had (edge_ne ebc) hbd
      (edge_ne ecd) eab ebc ecd nac h nbd) (four_inside ha hb hc hd)).elim
  · rfl

/-- A fourth vertex of the side that meets either endpoint of the induced
path `a, b, c` completes the induced cycle `a, b, c, d`.
The conclusion supplies the two closing edges and the second missing diagonal. -/
theorem induced_p3_closes_c4 {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False)
    {a b c d : TripleV 8}
    (hab : sideNeighbor U a b) (hbc : sideNeighbor U b c)
    (hac : a ≠ c) (nac : (KG3 8).edge a c = false)
    (hd : U d) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hend : (KG3 8).edge a d = true ∨ (KG3 8).edge c d = true) :
    (KG3 8).edge a d = true ∧ (KG3 8).edge c d = true ∧
      (KG3 8).edge b d = false := by
  obtain ⟨ha, hb, eab⟩ := hab
  obtain ⟨_, hc, ebc⟩ := hbc
  have ecb := ((KG3 8).symm c b).trans ebc
  have ⟨ead, ecd⟩ : (KG3 8).edge a d = true ∧ (KG3 8).edge c d = true := by
    rcases hend with ead | ecd
    · have eba := ((KG3 8).symm b a).trans eab
      have nca := ((KG3 8).symm c a).trans nac
      exact ⟨ead, path_end_forces_other hfree hc hb ha hd hac.symm hcd hbd
        ecb eba ead nca⟩
    · exact ⟨path_end_forces_other hfree ha hb hc hd hac had hbd
        eab ebc ecd nac, ecd⟩
  exact ⟨ead, ecd, common_neighbor_nonedge ecb ecd⟩

end Kneser3.KG83
