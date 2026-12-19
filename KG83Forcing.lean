import KG83Dissociation
import KG83Roots
import KG83Cut

namespace Kneser3.KG83

/-- A side containing an isolated three-vertex path and no four-vertex tree
has at most 22 vertices. -/
def ExcludeP3 : Prop :=
  ∀ (U : Side (TripleV 8)) (a b c : TripleV 8),
    (∀ C, treeFour C → inside C U → False) →
    Root3 U a b c → size (KG3 8) U ≤ 22

/-- A side containing an isolated four-cycle and no four-vertex tree
has at most 22 vertices. -/
def ExcludeC4 : Prop :=
  ∀ (U : Side (TripleV 8)) (a b c d : TripleV 8),
    (∀ C, treeFour C → inside C U → False) →
    Root4 U a b c d → size (KG3 8) U ≤ 22

theorem treeForcing_of_exclusions (excludeP3 : ExcludeP3)
    (excludeC4 : ExcludeC4) : TreeForcing := by
  intro U hlarge
  apply Classical.byContradiction
  intro hmissing
  have hfree : ∀ C, treeFour C → inside C U → False :=
    fun C htree hinside => hmissing ⟨C, htree, hinside⟩
  have hdelta : DeltaLe1 U := by
    intro x y z hx hy hz hxy hxz
    apply Classical.byContradiction
    intro hyz
    have hyx : sideNeighbor U y x :=
      ⟨hy, hx, ((KG3 8).symm y x).trans hxy⟩
    have hxz' : sideNeighbor U x z := ⟨hx, hz, hxz⟩
    rcases rooted_cases hfree hyx hxz' hyz with hpath | ⟨d, hcycle⟩
    · have hsmall := excludeP3 U y x z hfree hpath
      omega
    · have hsmall := excludeC4 U y x z d hfree hcycle
      omega
  have hsmall := Katona.dissociation U hdelta
  omega

theorem sn34_of_exclusions (excludeP3 : ExcludeP3)
    (excludeC4 : ExcludeC4) : sn (KG3 8) = 34 :=
  sn34_of_forcing (treeForcing_of_exclusions excludeP3 excludeC4)

end Kneser3.KG83
