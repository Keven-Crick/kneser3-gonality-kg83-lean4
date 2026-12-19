import KG83ScrambleExact

namespace Kneser3.KG83

private abbrev Vertex := TripleV 8
private abbrev graph := KG3 8

private theorem listedSize (xs : List Vertex) (hn : xs.Nodup) :
    size graph (fun x => x ∈ xs) = (xs.length : Int) := by
  induction xs with
  | nil =>
    change tot graph.vs (fun x => bit (x ∈ ([] : List Vertex))) = 0
    rw [← tzero graph.vs]
    apply teq
    intro x
    simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have split (x : Vertex) :
        bit (x ∈ a :: xs) = bit (x = a) * 1 + bit (x ∈ xs) := by
      by_cases h : x = a
      · subst x
        simp [ha]
      · simp [h]
    unfold size at *
    simp only [split, tadd, delta a (fun _ => 1) graph.nodup (graph.full a), ih hxs,
      List.length_cons, Int.natCast_add, Int.natCast_one] <;> omega

private theorem edgeSymm {x y : Vertex} (h : graph.edge x y = true) :
    graph.edge y x = true :=
  (graph.symm y x).trans h

private theorem edgeNe {x y : Vertex} (h : graph.edge x y = true) : x ≠ y := by
  rintro rfl
  rw [graph.loop] at h
  contradiction

private def Attaches (U : Side Vertex) (a b c x : Vertex) : Prop :=
  U x ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
    ∃ p, p ∈ [b, a, c] ∧ graph.edge p x = true

private theorem attachesUnique {U : Side Vertex}
    (small : ∀ C, Egg graph C → inside C U → size graph C ≤ 4)
    {a b c d e : Vertex} (hba : sideNeighbor U b a) (hbc : sideNeighbor U b c)
    (hac : a ≠ c) (hd : Attaches U a b c d) (he : Attaches U a b c e) :
    d = e := by
  classical
  apply Classical.byContradiction
  intro hde
  obtain ⟨hd, had, hbd, hcd, p, hp, hpd⟩ := hd
  obtain ⟨he, hae, hbe, hce, q, hq, hqe⟩ := he
  let cert : EggCert Vertex := ⟨b, [(a, b), (c, b), (d, p), (e, q)]⟩
  have hq' : q ∈ [b, a, c, d] := by
    exact List.mem_append_left [d] hq
  have checked : chainOK graph [cert.root] cert.rest = true := by
    simp only [cert, chainOK, List.cons_append, List.nil_append]
    simp only [hp, hq', edgeSymm hba.2.2, edgeSymm hbc.2.2, edgeSymm hpd, edgeSymm hqe,
      List.mem_cons_self, decide_true, Bool.and_self]
  have hin : inside (eggSide cert) U := by
    intro x hx
    change x ∈ [b, a, c, d, e] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hba.1
    · exact hba.2.1
    · exact hbc.2.1
    · exact hd
    · exact he
  have hn : [b, a, c, d, e].Nodup := by
    simp [List.nodup_cons, edgeNe hba.2.2, edgeNe hbc.2.2,
      hac, had, hbd, hcd, hae, hbe, hce, hde]
  have hs : size graph (eggSide cert) = 5 := listedSize _ hn
  have h := small _ (egg_of_cert graph cert checked) hin
  omega

private theorem root3_size_le_22 {U : Side Vertex} {a b c : Vertex}
    (degree : MaxDegreeTwo U) (path : Root3 U a b c) : size graph U ≤ 22 := by
  obtain ⟨p, ha, hb, hc⟩ := root3_canonicalPath path
  have moved := (root3_moveSide_iff p U a b c).mpr path
  have deg2 := (maxDegreeTwo_moveSide_iff p U).mpr degree
  rw [← size_moveSide p U]
  rw [ha, hb] at moved
  rcases hc with h | h
  · rw [h] at moved
    exact Int.le_trans (oneOverlap _ deg2 moved) (by decide : (21 : Int) ≤ 22)
  · rw [h] at moved
    exact twoOverlap _ deg2 moved

/-- A side of maximum degree two with no egg of size five or larger has size at most 23. -/
theorem size_le_23_of_maxDegreeTwo (U : Side (TripleV 8)) (degree : MaxDegreeTwo U)
    (small : ∀ C, Egg (KG3 8) C → inside C U → size (KG3 8) C ≤ 4) :
    size (KG3 8) U ≤ 23 := by
  classical
  by_cases hdelta : DeltaLe1 U
  · exact Int.le_trans (Katona.dissociation U hdelta) (by decide : (21 : Int) ≤ 23)
  have pair : ∃ b a c, sideNeighbor U b a ∧ sideNeighbor U b c ∧ a ≠ c := by
    apply Classical.byContradiction
    intro hn
    apply hdelta
    intro b a c hb ha hc hba hbc
    apply Classical.byContradiction
    intro hac
    exact hn ⟨b, a, c, ⟨hb, ha, hba⟩, ⟨hb, hc, hbc⟩, hac⟩
  obtain ⟨b, a, c, hba, hbc, hac⟩ := pair
  have trim : ∃ W : Side Vertex, inside W U ∧ size graph U ≤ size graph W + 1 ∧
      W a ∧ W b ∧ W c ∧ ∀ x, W x → ¬ Attaches U a b c x := by
    by_cases h : ∃ d, Attaches U a b c d
    · obtain ⟨d, hd⟩ := h
      let W : Side Vertex := fun x => U x ∧ x ≠ d
      refine ⟨W, fun _ hx => hx.1, ?_, ⟨hba.2.1, hd.2.1⟩,
        ⟨hba.1, hd.2.2.1⟩, ⟨hbc.2.1, hd.2.2.2.1⟩, ?_⟩
      · have split (x : Vertex) : bit (U x) = bit (W x) + bit (x = d) * 1 := by
          by_cases hx : x = d
          · subst x
            simp [W, hd.1]
          · simp [W, hx]
        unfold size
        rw [teq split, tadd, delta d (fun _ => 1) graph.nodup (graph.full d)]
        exact Int.le_refl _
      · intro x hx hattaches
        exact hx.2 (attachesUnique small hba hbc hac hattaches hd)
    · exact ⟨U, fun _ hx => hx, by omega, hba.2.1, hba.1, hbc.2.1,
        fun x _ hx => h ⟨x, hx⟩⟩
  obtain ⟨W, hin, hsize, ha, hb, hc, hisolated⟩ := trim
  have path : Root3 W a b c := by
    refine ⟨(edgeNe hba.2.2).symm, hac, edgeNe hbc.2.2,
      ⟨ha, hb, edgeSymm hba.2.2⟩, ⟨hb, hc, hbc.2.2⟩,
      common_neighbor_nonedge hba.2.2 hbc.2.2, ?_⟩
    intro x hx hax hbx hcx
    have nonedge (p : Vertex) (hp : p ∈ [b, a, c]) : graph.edge p x = false := by
      cases hpx : graph.edge p x
      · rfl
      · exact False.elim (hisolated x hx ⟨hin x hx, hax, hbx, hcx, p, hp, hpx⟩)
    exact ⟨nonedge a (by simp), nonedge b (by simp), nonedge c (by simp)⟩
  have degreeW : MaxDegreeTwo W := by
    intro x y z w hxy hxz hxw hyz hyw hzw
    have lift {u v : Vertex} (h : sideNeighbor W u v) : sideNeighbor U u v :=
      ⟨hin u h.1, hin v h.2.1, h.2.2⟩
    exact degree (lift hxy) (lift hxz) (lift hxw) hyz hyw hzw
  have bound := root3_size_le_22 degreeW path
  change size graph U ≤ 23
  omega

#print axioms size_le_23_of_maxDegreeTwo

end Kneser3.KG83
