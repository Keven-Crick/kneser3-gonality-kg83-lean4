import KG83CycleBound
import KG83OneOverlap
import KG83TwoOverlap

namespace Kneser3.KG83

theorem excludePath : ExcludeP3 := by
  intro U a b c hfree path
  obtain ⟨p, ha, hb, hc⟩ := root3_canonicalPath path
  have moved := (root3_moveSide_iff p U a b c).mpr path
  have deg2 := (maxDegreeTwo_moveSide_iff p U).mpr (maxDegreeTwo_of_treeFour_free hfree)
  rw [← size_moveSide p U]
  rw [ha, hb] at moved
  rcases hc with h | h
  · rw [h] at moved
    exact Int.le_trans (oneOverlap _ deg2 moved) (by decide : (21 : Int) ≤ 22)
  · rw [h] at moved
    exact twoOverlap _ deg2 moved

theorem treeForcing8 : TreeForcing := treeForcing_of_exclusions excludePath excludeCycle

theorem scrambleExact8 : sn (KG3 8) = 34 := sn34_of_forcing treeForcing8
end Kneser3.KG83
