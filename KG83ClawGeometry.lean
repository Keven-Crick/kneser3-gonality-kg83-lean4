import KG83Transitive
import KG83Structure

namespace Kneser3.KG83

open Katona

private abbrev Vertex := TripleV 8

private def hub : Vertex := t8 0 1 2

private def hubNeighbors : List Vertex :=
  [t8 3 4 5, t8 3 4 6, t8 3 4 7, t8 3 5 6, t8 3 5 7,
    t8 3 6 7, t8 4 5 6, t8 4 5 7, t8 4 6 7, t8 5 6 7]

private theorem mem_hubNeighbors {v : Vertex} (h : disj3 hub v = true) :
    v ∈ hubNeighbors := by
  have he : T8.filter (disj3 hub) = hubNeighbors := by decide +kernel
  rw [← he]
  exact List.mem_filter.mpr ⟨by simpa only [vs_eq] using (KG3 8).full v, h⟩

private structure Star where
  center : Vertex
  leaves : List Vertex

private def Star.members (s : Star) : List Vertex := s.center :: s.leaves

private def tailPairs : List {p : PairV 8 // (3 : Fin 8) ≤ p.val.1} :=
  ((pairs 8).filter (fun p => decide ((3 : Fin 8) ≤ p.val.1))).pmap
    (fun p h => ⟨p, h⟩) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private def liftPair (i : Fin 8) (hi : i < 3)
    (p : {p : PairV 8 // (3 : Fin 8) ≤ p.val.1}) : Vertex :=
  ⟨(i, p.val.val.1, p.val.val.2), Fin.lt_of_lt_of_le hi p.property, p.val.property⟩

/-- Try a pair for the center and two other pairs disjoint from it. Each
neighbor pair gives two leaves, using labels 1 and 2. Each original claw
leaf rules out exactly its complementary pair in the five tail labels. -/
private def candidates : List Star :=
  tailPairs.flatMap fun p =>
    let w := liftPair 0 (by decide) p
    let others := tailPairs.filter fun q => disj3 w (liftPair 1 (by decide) q)
    others.flatMap fun q =>
      (others.filter (fun r => decide (q.val ≠ r.val))).map fun r =>
        ⟨w, [liftPair 1 (by decide) q, liftPair 2 (by decide) q,
          liftPair 1 (by decide) r, liftPair 2 (by decide) r]⟩

private def meetsClaw (s : Star) (a c d : Vertex) : Bool :=
  s.members.all fun v => !(disj3 v hub || disj3 v a || disj3 v c || disj3 v d)

set_option maxHeartbeats 2000000 in
private theorem normalizedCertificate :
    hubNeighbors.all (fun a => hubNeighbors.all (fun c => hubNeighbors.all (fun d =>
      if a = c ∨ a = d ∨ c = d then true
      else candidates.any (fun s => meetsClaw s a c d)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem candidateCertificate :
    candidates.all (fun s =>
      s.leaves.all (disj3 s.center) &&
      decide (tot T8 (fun v => if v ∈ s.members then 1 else 0) = 5)) = true := by
  decide +kernel

private theorem normalizedStar {a c d : Vertex}
    (ha : disj3 hub a = true) (hc : disj3 hub c = true) (hd : disj3 hub d = true)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ∃ (C : Side Vertex) (w : Vertex), C w ∧ size (KG3 8) C = 5 ∧
      (∀ v, C v → v ≠ w → disj3 w v = true) ∧
      (∀ v, C v → disj3 v hub = false ∧ disj3 v a = false ∧
        disj3 v c = false ∧ disj3 v d = false) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp normalizedCertificate a (mem_hubNeighbors ha))
      c (mem_hubNeighbors hc)) d (mem_hubNeighbors hd)
  simp only [hac, had, hcd, or_self, ite_false] at h
  obtain ⟨s, hs, hmeet⟩ := List.any_eq_true.mp h
  have hvalid := List.all_eq_true.mp candidateCertificate s hs
  simp only [Bool.and_eq_true] at hvalid
  obtain ⟨hedge, hsize⟩ := hvalid
  refine ⟨fun v => v ∈ s.members, s.center, List.mem_cons_self, ?_, ?_, ?_⟩
  · rw [size_dec]
    exact of_decide_eq_true hsize
  · intro v hv hne
    exact List.all_eq_true.mp hedge v ((List.mem_cons.mp hv).resolve_left hne)
  · intro v hv
    have h := List.all_eq_true.mp hmeet v hv
    simpa only [Bool.not_eq_true', Bool.or_eq_false_iff, and_assoc] using h

private theorem relabel_size (p : Orbit.Relabeling) (C : Side Vertex) :
    size (KG3 8) (fun v => C (relabelTriple p v)) = size (KG3 8) C := by
  have sum_eq {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp [Int.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa only [size, vs_eq, tot, List.map_map, Function.comp_def] using
    sum_eq ((T8_reindex p).map (fun v => bit (C v)))

private theorem star_egg {C : Side Vertex} {w : Vertex} (hw : C w)
    (hstar : ∀ v, C v → v ≠ w → (KG3 8).edge w v = true) : Egg (KG3 8) C := by
  refine ⟨⟨w, hw⟩, ?_⟩
  intro A ⟨x, hx, hAx⟩ ⟨y, hy, hAy⟩
  by_cases hAw : A w
  · exact ⟨w, y, hw, hy, hAw, hAy, hstar y hy (fun e => hAy (e.symm ▸ hAw))⟩
  · exact ⟨x, w, hx, hw, hAx, hAw,
      ((KG3 8).symm x w).trans (hstar x hx (fun e => hAw (e ▸ hAx)))⟩

/-- The common nonneighbors of a claw contain a five-vertex egg with a
vertex adjacent to each of its four other vertices. -/
theorem claw_common_nonneighbors_egg {a b c d : TripleV 8}
    (hba : (KG3 8).edge b a = true) (hbc : (KG3 8).edge b c = true)
    (hbd : (KG3 8).edge b d = true) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ∃ C : Side (TripleV 8), Egg (KG3 8) C ∧ size (KG3 8) C = 5 ∧
      (∀ v, C v → (KG3 8).edge v b = false ∧ (KG3 8).edge v a = false ∧
        (KG3 8).edge v c = false ∧ (KG3 8).edge v d = false) ∧
      ∃ w, C w ∧ ∀ v, C v → v ≠ w → (KG3 8).edge w v = true := by
  obtain ⟨p, hp⟩ := tripleTransitive b hub
  have edge (x y : Vertex) : disj3 (relabelTriple p x) (relabelTriple p y) =
      (KG3 8).edge x y := disj3_relabelTriple p x y
  have inj {x y : Vertex} (h : relabelTriple p x = relabelTriple p y) : x = y := by
    simpa only [relabelTriple_inverse] using congrArg (relabelTriple p.inverse) h
  have leaf {x : Vertex} (h : (KG3 8).edge b x = true) :
      disj3 hub (relabelTriple p x) = true := by
    rw [← hp, edge]
    exact h
  obtain ⟨C, w, hw, hsize, hstar, hmeet⟩ := normalizedStar
    (leaf hba) (leaf hbc) (leaf hbd) (hac ∘ inj) (had ∘ inj) (hcd ∘ inj)
  let D : Side Vertex := fun v => C (relabelTriple p v)
  let z := relabelTriple p.inverse w
  have hz : relabelTriple p z = w := relabelTriple_inverse_right p w
  have hzD : D z := by
    change C (relabelTriple p z)
    rw [hz]
    exact hw
  have star (v : Vertex) (hv : D v) (hne : v ≠ z) : (KG3 8).edge z v = true := by
    rw [← edge, hz]
    exact hstar _ hv (fun e => hne (inj (e.trans hz.symm)))
  refine ⟨D, star_egg hzD star, (relabel_size p C).trans hsize, ?_, z, hzD, star⟩
  intro v hv
  simpa only [← hp, edge] using hmeet (relabelTriple p v) hv

#print axioms claw_common_nonneighbors_egg

end Kneser3.KG83
