import KG83Structure

namespace Kneser3.KG83

/-- The ordered path `a, b, c` is an isolated induced component of the side. -/
def Root3 (U : Side (TripleV 8)) (a b c : TripleV 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  sideNeighbor U a b ∧ sideNeighbor U b c ∧ (KG3 8).edge a c = false ∧
  (∀ x, U x → a ≠ x → b ≠ x → c ≠ x →
    (KG3 8).edge a x = false ∧ (KG3 8).edge b x = false ∧
      (KG3 8).edge c x = false)

/-- The ordered cycle `a, b, c, d` is an isolated induced component of the side. -/
def Root4 (U : Side (TripleV 8)) (a b c d : TripleV 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  sideNeighbor U a b ∧ sideNeighbor U b c ∧
  sideNeighbor U a d ∧ sideNeighbor U c d ∧
  (KG3 8).edge a c = false ∧ (KG3 8).edge b d = false ∧
  (∀ x, U x → a ≠ x → b ≠ x → c ≠ x → d ≠ x →
    (KG3 8).edge a x = false ∧ (KG3 8).edge b x = false ∧
      (KG3 8).edge c x = false ∧ (KG3 8).edge d x = false)

private theorem roots_edge_ne {a b : TripleV 8}
    (h : (KG3 8).edge a b = true) : a ≠ b := by
  intro heq
  subst b
  rw [(KG3 8).loop a] at h
  cases h

private theorem roots_neighbor_symm {U : Side (TripleV 8)} {a b : TripleV 8}
    (h : sideNeighbor U a b) : sideNeighbor U b a :=
  ⟨h.2.1, h.1, ((KG3 8).symm b a).trans h.2.2⟩

private theorem roots_nonedge {a b : TripleV 8}
    (h : (KG3 8).edge a b = true → False) : (KG3 8).edge a b = false := by
  cases he : (KG3 8).edge a b
  · rfl
  · exact (h he).elim

private theorem roots_saturated {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False)
    {v p q x : TripleV 8}
    (hp : sideNeighbor U v p) (hq : sideNeighbor U v q)
    (hx : U x) (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x) :
    (KG3 8).edge v x = false :=
  roots_nonedge (fun he =>
    no_three_side_neighbors hfree hp hq ⟨hp.1, hx, he⟩ hpq hpx hqx)

/-- A rooted two-edge path on a tree-four-free side lies in an isolated
three-vertex path or an isolated four-cycle. -/
theorem rooted_cases {U : Side (TripleV 8)}
    (hfree : ∀ C, treeFour C → inside C U → False)
    {a b c : TripleV 8}
    (hab : sideNeighbor U a b) (hbc : sideNeighbor U b c)
    (hac : a ≠ c) : Root3 U a b c ∨ ∃ d, Root4 U a b c d := by
  classical
  have hba := roots_neighbor_symm hab
  have hcb := roots_neighbor_symm hbc
  have nab := roots_edge_ne hab.2.2
  have nbc := roots_edge_ne hbc.2.2
  have nac := common_neighbor_nonedge hba.2.2 hbc.2.2
  by_cases h : ∃ d, U d ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      ((KG3 8).edge a d = true ∨ (KG3 8).edge c d = true)
  · obtain ⟨d, hd, had, hbd, hcd, hend⟩ := h
    obtain ⟨ead, ecd, nbd⟩ :=
      induced_p3_closes_c4 hfree hab hbc hac nac hd had hbd hcd hend
    have hadEdge : sideNeighbor U a d := ⟨hab.1, hd, ead⟩
    have hcdEdge : sideNeighbor U c d := ⟨hbc.2.1, hd, ecd⟩
    refine Or.inr ⟨d, nab, hac, had, nbc, hbd, hcd, hab, hbc,
      hadEdge, hcdEdge, nac, nbd, ?_⟩
    intro x hx hax hbx hcx hdx
    exact ⟨roots_saturated hfree hab hadEdge hx hbd hbx hdx,
      roots_saturated hfree hba hbc hx hac hax hcx,
      roots_saturated hfree hcb hcdEdge hx hbd hbx hdx,
      roots_saturated hfree (roots_neighbor_symm hadEdge)
        (roots_neighbor_symm hcdEdge) hx hac hax hcx⟩
  · refine Or.inl ⟨nab, hac, nbc, hab, hbc, nac, ?_⟩
    intro x hx hax hbx hcx
    exact ⟨roots_nonedge (fun e => h ⟨x, hx, hax, hbx, hcx, Or.inl e⟩),
      roots_saturated hfree hba hbc hx hac hax hcx,
      roots_nonedge (fun e => h ⟨x, hx, hax, hbx, hcx, Or.inr e⟩)⟩

end Kneser3.KG83
