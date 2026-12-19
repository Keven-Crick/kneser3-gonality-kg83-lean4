import KG83Transitive

namespace Kneser3.KG83.Katona

private theorem order_length {c : List (Fin 8)} (hc : c ∈ Orbit.orders) :
    c.length = 8 :=
  (Orbit.mem_orders.mp hc).length_eq.trans List.length_finRange

private def labelAt (c : List (Fin 8)) (hc : c ∈ Orbit.orders) (i : Fin 8) : Fin 8 :=
  c[i.val]'((order_length hc).symm ▸ i.isLt)

private theorem labelAt_injective {c : List (Fin 8)} (hc : c ∈ Orbit.orders)
    {i j : Fin 8} (h : labelAt c hc i = labelAt c hc j) : i = j := by
  have hn := (Orbit.mem_orders.mp hc).symm.nodup (List.nodup_finRange 8)
  apply Fin.ext
  exact List.nodup_iff_eq_of_getElem_eq.mp hn i.val j.val
    ((order_length hc).symm ▸ i.isLt) ((order_length hc).symm ▸ j.isLt) h

private theorem labelAt_surjective {c : List (Fin 8)} (hc : c ∈ Orbit.orders) (a : Fin 8) :
    ∃ i : Fin 8, labelAt c hc i = a := by
  have ha : a ∈ c := (Orbit.mem_orders.mp hc).mem_iff.mpr (List.mem_finRange a)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  exact ⟨⟨i, order_length hc ▸ hi⟩, he⟩

private noncomputable def validPositions (c : List (Fin 8)) (hc : c ∈ Orbit.orders) :
    Orbit.Relabeling where
  forward a := Classical.choose (labelAt_surjective hc a)
  backward := labelAt c hc
  backward_forward a := Classical.choose_spec (labelAt_surjective hc a)
  forward_backward _i := labelAt_injective hc (Classical.choose_spec (labelAt_surjective hc _))

/-- The inverse of the list's index-to-label map, with identity on invalid lists. -/
noncomputable def positions (c : List (Fin 8)) : Orbit.Relabeling := by
  classical
  exact if hc : c ∈ Orbit.orders then validPositions c hc else Orbit.Relabeling.identity

theorem positions_of_not_mem_orders {c : List (Fin 8)} (hc : c ∉ Orbit.orders) :
    positions c = Orbit.Relabeling.identity := by
  simp only [positions, dite_eq_right hc]

theorem positions_backward_eq_getElem {c : List (Fin 8)} (hc : c ∈ Orbit.orders)
    (i : Fin 8) : (positions c).backward i = c[i.val]'((order_length hc).symm ▸ i.isLt) := by
  simp only [positions, dite_eq_left hc, validPositions, labelAt]

theorem positions_forward_getElem {c : List (Fin 8)} (hc : c ∈ Orbit.orders)
    (i : Fin 8) : (positions c).forward (c[i.val]'((order_length hc).symm ▸ i.isLt)) = i := by
  rw [← positions_backward_eq_getElem hc i]
  exact (positions c).forward_backward i

private theorem relabeling_eq_of_backward_eq (p q : Orbit.Relabeling)
    (hb : p.backward = q.backward) : p = q := by
  have hf : p.forward = q.forward := by
    funext a
    have h : p.backward (q.forward a) = a := by
      rw [hb]
      exact q.backward_forward a
    calc
      p.forward a = p.forward (p.backward (q.forward a)) := congrArg p.forward h.symm
      _ = q.forward a := p.forward_backward _
  cases p
  cases q
  cases hf
  cases hb
  rfl

theorem map_mem_orders (p : Orbit.Relabeling) {c : List (Fin 8)}
    (hc : c ∈ Orbit.orders) : c.map p.forward ∈ Orbit.orders :=
  (Orbit.orders_reindex p).mem_iff.mp (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem positions_map (p : Orbit.Relabeling) {c : List (Fin 8)}
    (hc : c ∈ Orbit.orders) :
    positions (c.map p.forward) = (positions c).compose p.inverse := by
  apply relabeling_eq_of_backward_eq
  funext i
  change (positions (c.map p.forward)).backward i = p.forward ((positions c).backward i)
  rw [positions_backward_eq_getElem (map_mem_orders p hc) i, positions_backward_eq_getElem hc i]
  exact List.getElem_map p.forward

/-- Singleton weight in the coordinates of the given order. -/
noncomputable def ws (c : List (Fin 8)) (a : TripleV 8) : Nat :=
  singletonWeight (relabelTriple (positions c) a)

/-- Disjoint-pair weight in the coordinates of the given order. -/
noncomputable def wp (c : List (Fin 8)) (b : TripleV 8 × TripleV 8) : Nat :=
  pairWeight (relabelPair (positions c) b)

theorem ws_reindex (singleRef : TripleV 8) :
    ∀ a ∈ T8, ∃ p : Orbit.Relabeling,
      ∀ c ∈ Orbit.orders, ws c a = ws (c.map p.forward) singleRef := by
  intro a _
  obtain ⟨p, hp⟩ := tripleTransitive a singleRef
  refine ⟨p, ?_⟩
  intro c hc
  rw [ws, ws, positions_map p hc, relabelTriple_compose, ← hp, relabelTriple_inverse]

theorem wp_reindex (pairRef : TripleV 8 × TripleV 8) (hRef : pairRef ∈ pairs8) :
    ∀ b ∈ pairs8, ∃ p : Orbit.Relabeling,
      ∀ c ∈ Orbit.orders, wp c b = wp (c.map p.forward) pairRef := by
  intro b hb
  obtain ⟨p, hp⟩ := pairTransitive b pairRef hb hRef
  refine ⟨p, ?_⟩
  intro c hc
  rw [wp, wp, positions_map p hc, relabelPair_compose _ _ hRef, ← hp,
    relabelPair_inverse p hb]

#print axioms positions
#print axioms positions_of_not_mem_orders
#print axioms positions_backward_eq_getElem
#print axioms positions_forward_getElem
#print axioms map_mem_orders
#print axioms positions_map
#print axioms ws
#print axioms wp
#print axioms ws_reindex
#print axioms wp_reindex

end Kneser3.KG83.Katona
