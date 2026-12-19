import Kneser3

/-!
# KG(8,3) certificate overlay

Bridge lemmas and TEMPLATE theorems so that certified sprint results for the Kneser graph KG(8,3) can be
formalized directly on top of the `Kneser3` package, which is imported
UNMODIFIED. Pure `Init` (via `Kneser3`), no new axioms.

* Bridge: an explicit literal enumeration `T8` of the 56 vertices, proved equal to `triples 8` (so complete and
  duplicate-free); an index bijection `tri` / `idx` with `Fin 56`; transports of `size`, `cut`, `deg`, `lap` and
  `fire` to decidable computations over `T8`; the regular degree 10.
* (a) Upper template `upper_of_cert`: `dgon (KG3 8) ≤ t` from an explicit divisor and one firing vector per target,
  checked by a single Boolean `upperCheck` (decide-checkable).
* (b) Lower template `lower_of_certs`: `t ≤ sn (KG3 8)` from explicit eggs, each with a BFS parent list (root, then
  vertices each adjacent to an earlier parent), plus a hitting-number certificate and an egg-cut certificate. The egg-cut
  part can be discharged by `eggGE_of_shore` (the small-shore lemma from `spectral_cut`) from a minimum egg size; the
  hitting part is a hypothesis to be discharged by a checked UNSAT certificate (pending; not in this overlay).
* Sanity: `kg83_sanity`: `18 ≤ sn ≤ dgon ≤ 35`, the upper end through template (a) with the explicit degree-35
  star-complement divisor `starCert` (decide-checked), the lower end through the template wrapper with the edge
  scramble.
-/

namespace Kneser3
namespace KG83

/-! ### Bridge: the 56 vertices -/

def t8 (a b c : Nat) (h : a < b ∧ b < c ∧ c < 8 := by decide) : TripleV 8 :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, h.2.2⟩), ⟨h.1, h.2.1⟩⟩

/-- Explicit enumeration of the 56 vertices of KG(8,3), in the order of `triples 8`. -/
def T8 : List (TripleV 8) := [
  t8 0 1 2,
  t8 0 1 3,
  t8 0 1 4,
  t8 0 1 5,
  t8 0 1 6,
  t8 0 1 7,
  t8 0 2 3,
  t8 0 2 4,
  t8 0 2 5,
  t8 0 2 6,
  t8 0 2 7,
  t8 0 3 4,
  t8 0 3 5,
  t8 0 3 6,
  t8 0 3 7,
  t8 0 4 5,
  t8 0 4 6,
  t8 0 4 7,
  t8 0 5 6,
  t8 0 5 7,
  t8 0 6 7,
  t8 1 2 3,
  t8 1 2 4,
  t8 1 2 5,
  t8 1 2 6,
  t8 1 2 7,
  t8 1 3 4,
  t8 1 3 5,
  t8 1 3 6,
  t8 1 3 7,
  t8 1 4 5,
  t8 1 4 6,
  t8 1 4 7,
  t8 1 5 6,
  t8 1 5 7,
  t8 1 6 7,
  t8 2 3 4,
  t8 2 3 5,
  t8 2 3 6,
  t8 2 3 7,
  t8 2 4 5,
  t8 2 4 6,
  t8 2 4 7,
  t8 2 5 6,
  t8 2 5 7,
  t8 2 6 7,
  t8 3 4 5,
  t8 3 4 6,
  t8 3 4 7,
  t8 3 5 6,
  t8 3 5 7,
  t8 3 6 7,
  t8 4 5 6,
  t8 4 5 7,
  t8 4 6 7,
  t8 5 6 7]

theorem triples8_eq : triples 8 = T8 := by
  decide +kernel

theorem T8_length : T8.length = 56 := by
  decide

theorem T8_full (x : TripleV 8) : x ∈ T8 := triples8_eq ▸ triples_full x

theorem T8_nodup : T8.Nodup := triples8_eq ▸ triples_nodup 8

theorem vs_eq : (KG3 8).vs = T8 := triples8_eq

/-- Position of an element in a list (length if absent). -/
def posIn {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else posIn x ys + 1

/-- Vertex number i. -/
def tri (i : Fin 56) : TripleV 8 := T8.getD i.val (t8 0 1 2)

/-- Index of a vertex. -/
def idx (x : TripleV 8) : Fin 56 := ⟨posIn x T8 % 56, Nat.mod_lt _ (by decide)⟩

theorem idx_tri : ∀ i : Fin 56, idx (tri i) = i := by
  decide +kernel

theorem tri_idx_mem : ∀ x ∈ T8, tri (idx x) = x := by
  decide +kernel

theorem tri_idx (x : TripleV 8) : tri (idx x) = x := tri_idx_mem x (T8_full x)

theorem tri_inj {i j : Fin 56} (h : tri i = tri j) : i = j := by
  have := congrArg idx h
  rwa [idx_tri, idx_tri] at this

/-- Adjacency (disjointness) on indices. -/
def adjIdx (i j : Fin 56) : Bool := disj3 (tri i) (tri j)

theorem edge_idx (x y : TripleV 8) : (KG3 8).edge x y = adjIdx (idx x) (idx y) := by
  unfold adjIdx
  (rw [tri_idx, tri_idx]) <;> rfl

/-- Every vertex of KG(8,3) has degree 10. -/
theorem kg83_regular (x : TripleV 8) : tot (KG3 8).vs (adj (KG3 8) x) = 10 := by
  rw [degree_formula3 (by decide) x]
  decide

/-! ### Transport of size, cut, degree, Laplacian and firing to computations over `T8` -/

theorem size_dec (A : Side (TripleV 8)) [DecidablePred A] :
    size (KG3 8) A = tot T8 (fun x => if A x then 1 else 0) := by
  unfold size
  rw [vs_eq]
  apply teq
  intro x
  by_cases h : A x <;> simp [h]

theorem cut_dec (A : Side (TripleV 8)) [DecidablePred A] :
    cut (KG3 8) A = tot T8 (fun x => tot T8 (fun y =>
      (if A x then 1 else 0) * (if disj3 x y then 1 else 0) * (if A y then 0 else 1))) := by
  unfold cut
  rw [vs_eq]
  apply teq
  intro x
  apply teq
  intro y
  unfold adj
  by_cases hx : A x <;> by_cases hy : A y <;> simp [hx, hy] <;> rfl

def deg8 (D : TripleV 8 → Int) : Int := tot T8 D

def lap8 (f : TripleV 8 → Int) (x : TripleV 8) : Int :=
  tot T8 (fun y => (if disj3 x y then 1 else 0) * (f x - f y))

def fire8 (D f : TripleV 8 → Int) (x : TripleV 8) : Int := D x - lap8 f x

theorem deg_eq (D : TripleV 8 → Int) : deg (KG3 8) D = deg8 D := by
  unfold deg deg8
  rw [vs_eq]

theorem lap_eq (f : TripleV 8 → Int) (x : TripleV 8) : lap (KG3 8) f x = lap8 f x := by
  unfold lap lap8
  (rw [vs_eq]) <;> rfl

theorem fire_eq (D f : TripleV 8 → Int) (x : TripleV 8) : fire (KG3 8) D f x = fire8 D f x := by
  unfold fire fire8
  rw [lap_eq]

/-! ### (a) Upper template: `dgon (KG3 8) ≤ t` -/

/-- An upper certificate: a divisor and one firing vector per target vertex. -/
structure UpperCert where
  t : Int
  D : TripleV 8 → Int
  F : TripleV 8 → TripleV 8 → Int

/-- The decide-checkable conditions: D ≥ 0, deg D = t, and for every target x the fired divisor is effective and
    positive at x. -/
def upperCheck (c : UpperCert) : Bool :=
  T8.all (fun x => decide (0 ≤ c.D x)) &&
  decide (deg8 c.D = c.t) &&
  T8.all (fun x => T8.all (fun y => decide (0 ≤ fire8 c.D (c.F x) y)) && decide (0 < fire8 c.D (c.F x) x))

theorem upperCheck_sound (c : UpperCert) (h : upperCheck c = true) :
    Effective c.D ∧ RankOne (KG3 8) c.D ∧ deg (KG3 8) c.D = c.t := by
  simp only [upperCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun x => h1 x (T8_full x), fun x => ⟨c.F x, fun y => ?_, ?_⟩, by rw [deg_eq]; exact h2⟩
  · rw [fire_eq]
    exact (h3 x (T8_full x)).1 y (T8_full y)
  · rw [fire_eq]
    exact (h3 x (T8_full x)).2

/-- **Template (a):** a checked upper certificate bounds the divisorial gonality of KG(8,3). -/
theorem upper_of_cert (c : UpperCert) (h : upperCheck c = true) : dgon (KG3 8) ≤ c.t := by
  obtain ⟨_, hr, hd⟩ := upperCheck_sound c h
  have := rank_lower (KG3 8) c.D hr
  rw [hd] at this
  exact this

/-- Table reader for certificates given as nested lists indexed by the sorted triple (a, b, c). -/
def look3 {α : Type} (T : List (List (List α))) (dflt : α) (x : TripleV 8) : α :=
  ((T.getD x.val.1.val []).getD x.val.2.1.val []).getD x.val.2.2.val dflt

/-- Table reader for certificates given as a list indexed by `idx`. -/
def lookIdx {α : Type} (T : List α) (dflt : α) (x : TripleV 8) : α := T.getD (idx x).val dflt

/-! ### (b) Lower template: `t ≤ sn (KG3 8)` -/

variable {V : Type}

/-- An egg certificate: a root, then (vertex, parent) pairs, each parent an earlier vertex. -/
structure EggCert (V : Type) where
  root : V
  rest : List (V × V)

def eggMembers (e : EggCert V) : List V := e.root :: e.rest.map Prod.fst

abbrev eggSide (e : EggCert V) : Side V := fun z => z ∈ eggMembers e

/-- BFS parent check: every listed vertex is adjacent to a parent already seen. -/
def chainOK [DecidableEq V] (G : Graph V) : List V → List (V × V) → Bool
  | _, [] => true
  | seen, (v, w) :: rest => decide (w ∈ seen) && G.edge v w && chainOK G (seen ++ [v]) rest

theorem chain_same [DecidableEq V] (G : Graph V) (A : Side V) (r : V) (M : List V)
    (hnc : ∀ a ∈ M, ∀ b ∈ M, G.edge a b = true → (A a ↔ A b)) :
    ∀ (rest : List (V × V)) (seen : List V), chainOK G seen rest = true →
      (∀ x ∈ seen, x ∈ M ∧ (A x ↔ A r)) → (∀ q ∈ rest, q.1 ∈ M) →
      ∀ q ∈ rest, (A q.1 ↔ A r)
  | [], _, _, _, _ => fun _ h => nomatch h
  | (v, w) :: rest, seen, h, hs, hm => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hw, he⟩, hr⟩ := h
    have hvM : v ∈ M := hm (v, w) (List.mem_cons.mpr (Or.inl rfl))
    have hv : A v ↔ A r := (hnc v hvM w (hs w hw).1 he).trans (hs w hw).2
    have hs' : ∀ x ∈ seen ++ [v], x ∈ M ∧ (A x ↔ A r) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨hvM, hv⟩
    have ih := chain_same G A r M hnc rest (seen ++ [v]) hr hs'
      (fun q hq => hm q (List.mem_cons.mpr (Or.inr hq)))
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hv
    · exact ih q hq

theorem egg_of_cert [DecidableEq V] (G : Graph V) (e : EggCert V)
    (h : chainOK G [e.root] e.rest = true) : Egg G (eggSide e) := by
  refine ⟨⟨e.root, List.mem_cons.mpr (Or.inl rfl)⟩, ?_⟩
  intro A ⟨x, hx, hAx⟩ ⟨y, hy, hAy⟩
  apply Classical.byContradiction
  intro hno
  have hnc : ∀ a ∈ eggMembers e, ∀ b ∈ eggMembers e, G.edge a b = true → (A a ↔ A b) := by
    intro a ha b hb hab
    constructor
    · intro hA
      apply Classical.byContradiction
      intro hB
      exact hno ⟨a, b, ha, hb, hA, hB, hab⟩
    · intro hB
      apply Classical.byContradiction
      intro hA
      exact hno ⟨b, a, hb, ha, hB, hA, by rw [G.symm]; exact hab⟩
  have hall : ∀ z ∈ eggMembers e, (A z ↔ A e.root) := by
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · rw [hz]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      refine chain_same G A e.root (eggMembers e) hnc e.rest [e.root] h ?_ ?_ q hq
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact ⟨List.mem_cons.mpr (Or.inl rfl), Iff.rfl⟩
      · intro q hq
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))
  exact hAy ((hall y hy).mpr ((hall x hx).mp hAx))

theorem scramble_of_certs [DecidableEq V] (G : Graph V) (es : List (EggCert V))
    (h : es.all (fun e => chainOK G [e.root] e.rest) = true) : Scramble G (es.map eggSide) := by
  intro C hC
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
  exact egg_of_cert G e (List.all_eq_true.mp h e he)

/-- Wrapper: any valid scramble with both order bounds gives a lower bound on the scramble number of KG(8,3). -/
theorem lower_of_scramble (S : List (Side (TripleV 8))) (t : Int) (hs : Scramble (KG3 8) S)
    (hhit : hitGE (KG3 8) S t) (hcut : eggGE (KG3 8) S t) : t ≤ sn (KG3 8) :=
  (sn_max (KG3 8)).2 t ⟨S, hs, hhit, hcut⟩

/-- **Template (b):** explicit eggs (BFS-checked) plus a hitting bound and an egg-cut bound. -/
theorem lower_of_certs (es : List (EggCert (TripleV 8))) (t : Int)
    (hchk : es.all (fun e => chainOK (KG3 8) [e.root] e.rest) = true)
    (hhit : hitGE (KG3 8) (es.map eggSide) t) (hcut : eggGE (KG3 8) (es.map eggSide) t) :
    t ≤ sn (KG3 8) :=
  lower_of_scramble _ t (scramble_of_certs (KG3 8) es hchk) hhit hcut

/-! ### Small-shore egg-cut lemma from `spectral_cut` -/

theorem size_mono {C A : Side (TripleV 8)} (h : inside C A) : size (KG3 8) C ≤ size (KG3 8) A := by
  apply tle
  intro x
  by_cases hc : C x
  · have ha := h x hc
    simp [hc, ha]
  · by_cases ha : A x <;> simp [hc, ha]

theorem size_total (A : Side (TripleV 8)) : size (KG3 8) A + size (KG3 8) (outside A) = 56 := by
  rw [size_out]
  have : ((KG3 8).vs.length : Int) = 56 := by (rw [vs_eq, T8_length]) <;> rfl
  omega

/-- Spectral cut bound at n = 8: 7 |A| (56 - |A|) ≤ 56 cut(A). -/
theorem spectral8 (A : Side (TripleV 8)) :
    7 * size (KG3 8) A * (56 - size (KG3 8) A) ≤ 56 * cut (KG3 8) A := by
  have h := spectral_cut (n := 8) (by decide) A
  have c1 : choose3 (8 - 3) - (((8 : Nat) : Int) - 5) = 7 := by decide
  have c2 : choose3 8 = 56 := by decide
  rw [c1, c2] at h
  exact h

theorem shore_mono (m s : Int) (h1 : m ≤ s) (h2 : m ≤ 56 - s) :
    7 * m * (56 - m) ≤ 7 * s * (56 - s) := by
  have ha : 0 ≤ s - m := by omega
  have hb : 0 ≤ 56 - s - m := by omega
  have hp : 0 ≤ (s - m) * (56 - s - m) := Int.mul_nonneg ha hb
  have e1 : s * (56 - s) = m * (56 - m) + (s - m) * (56 - s - m) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm m s]
    omega
  have e2 : 7 * s * (56 - s) = 7 * (s * (56 - s)) := Int.mul_assoc 7 s (56 - s)
  have e3 : 7 * m * (56 - m) = 7 * (m * (56 - m)) := Int.mul_assoc 7 m (56 - m)
  rw [e2, e3, e1]
  omega

/-- **Small-shore lemma:** if every egg has at least m vertices and 56 t ≤ 7 m (56 - m), every egg-cut has size
    at least t. -/
theorem eggGE_of_shore (S : List (Side (TripleV 8))) (m t : Int)
    (hm : ∀ C ∈ S, m ≤ size (KG3 8) C) (ht : 56 * t ≤ 7 * m * (56 - m)) : eggGE (KG3 8) S t := by
  intro A ⟨⟨C, hC, hin⟩, ⟨C', hC', hin'⟩⟩
  have h1 : m ≤ size (KG3 8) A := Int.le_trans (hm C hC) (size_mono hin)
  have h2 : m ≤ size (KG3 8) (outside A) := Int.le_trans (hm C' hC') (size_mono hin')
  have htot := size_total A
  have hs := shore_mono m (size (KG3 8) A) h1 (by omega)
  have hsp := spectral8 A
  omega

theorem egg_size_ge (e : EggCert (TripleV 8)) (m : Int)
    (h : m ≤ tot T8 (fun x => if x ∈ eggMembers e then 1 else 0)) : m ≤ size (KG3 8) (eggSide e) := by
  rw [size_dec]
  exact h

/-! ### Interval composition -/

theorem kg83_interval {lo hi : Int} (hl : lo ≤ sn (KG3 8)) (hu : dgon (KG3 8) ≤ hi) :
    lo ≤ sn (KG3 8) ∧ sn (KG3 8) ≤ dgon (KG3 8) ∧ dgon (KG3 8) ≤ hi :=
  ⟨hl, sn_le_dgon (KG3 8), hu⟩

theorem kg83_exact {t : Int} (hl : t ≤ sn (KG3 8)) (hu : dgon (KG3 8) ≤ t) :
    sn (KG3 8) = t ∧ dgon (KG3 8) = t := by
  have := sn_le_dgon (KG3 8)
  omega

/-! ### Sanity instance: 18 ≤ sn ≤ dgon ≤ 35 -/

/-- The degree-35 star-complement divisor (one chip on every triple avoiding 0) with explicit firing vectors:
    zero for targets avoiding 0, and "fire everything except the target" for targets containing 0. -/
def starCert : UpperCert where
  t := 35
  D := fun x => if x.val.1.val = 0 then 0 else 1
  F := fun x y => if x.val.1.val = 0 then (if y = x then 0 else 1) else 0

theorem starCert_ok : upperCheck starCert = true := by
  decide +kernel

theorem kg83_upper_35 : dgon (KG3 8) ≤ 35 := upper_of_cert starCert starCert_ok

theorem kg83_lower_18 : 18 ≤ sn (KG3 8) := by
  apply lower_of_scramble (edgeEggs (KG3 8)) 18 (edges_valid (KG3 8))
  · intro A hA
    have h := edge_hit_lower (n := 8) (by decide) A hA
    have hv : (18 : Int) ≤ choose3 (8 - 1) := by decide
    omega
  · intro A hS
    have h := lambda2_lower (n := 8) (by decide) A hS
    have hv : 2 * choose3 (8 - 3) - 2 = 18 := by decide
    omega

/-- **Sanity:** the current interval 18 ≤ sn(KG(8,3)) ≤ dgon(KG(8,3)) ≤ 35, with the upper end through
    template (a). -/
theorem kg83_sanity : 18 ≤ sn (KG3 8) ∧ sn (KG3 8) ≤ dgon (KG3 8) ∧ dgon (KG3 8) ≤ 35 :=
  kg83_interval kg83_lower_18 kg83_upper_35

/-- Demonstration of template (b)'s egg machinery: a 2-star egg {012, 345, 567} with BFS parents. -/
def demoEgg : EggCert (TripleV 8) := ⟨t8 0 1 2, [(t8 3 4 5, t8 0 1 2), (t8 5 6 7, t8 0 1 2)]⟩

theorem demoEgg_ok : [demoEgg].all (fun e => chainOK (KG3 8) [e.root] e.rest) = true := by
  decide +kernel

theorem demoEgg_scramble : Scramble (KG3 8) ([demoEgg].map eggSide) :=
  scramble_of_certs (KG3 8) [demoEgg] demoEgg_ok

theorem demoEgg_size : 3 ≤ size (KG3 8) (eggSide demoEgg) :=
  egg_size_ge demoEgg 3 (by decide +kernel)

/-- Demonstration of the small-shore lemma: eggs of size ≥ 3 give egg-cut ≥ 19. -/
theorem demo_shore : eggGE (KG3 8) ([demoEgg].map eggSide) 19 := by
  apply eggGE_of_shore _ 3 19 _ (by decide)
  intro C hC
  rw [List.map_cons, List.map_nil, List.mem_singleton] at hC
  subst hC
  exact demoEgg_size

end KG83
end Kneser3
