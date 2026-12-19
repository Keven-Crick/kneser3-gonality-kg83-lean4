import Init

namespace Kneser3

/-- Integer sum over a list. -/
def tot {V : Type} (L : List V) (w : V → Int) : Int := (L.map w).sum

/-- Zero-one indicator of a proposition, valued in the integers. -/
noncomputable def bit (p : Prop) : Int :=
  @ite Int p (Classical.propDecidable p) 1 0

/-- A finite simple graph with a complete duplicate-free vertex list and symmetric loopless adjacency. -/
structure Graph (V : Type) where
  vs : List V
  nodup : vs.Nodup
  full : ∀ x, x ∈ vs
  edge : V → V → Bool
  symm : ∀ x y, edge x y = edge y x
  loop : ∀ x, edge x x = false

variable {V : Type}

/-- A subset of vertices, represented as a predicate. -/
abbrev Side (V : Type) := V → Prop

/-- An integer chip configuration (divisor). -/
abbrev Divisor (V : Type) := V → Int

/-- Complement of a vertex subset. -/
def outside (A : Side V) : Side V := fun x => ¬ A x

/-- Inclusion of vertex subsets. -/
def inside (C A : Side V) : Prop := ∀ x, C x → A x

/-- Nonempty intersection of vertex subsets. -/
def meets (C A : Side V) : Prop := ∃ x, C x ∧ A x

/-- Effective (debt-free) divisor. -/
def Effective (D : Divisor V) : Prop := ∀ x, 0 ≤ D x

/-- Positive support of a divisor. -/
def supp (D : Divisor V) : Side V := fun x => 0 < D x

variable (G : Graph V)

/-- Degree of a divisor. -/
def deg (D : Divisor V) : Int := tot G.vs D

/-- Zero-one adjacency entry. -/
def adj (x y : V) : Int := if G.edge x y then 1 else 0

/-- Combinatorial Laplacian applied to a firing vector. -/
def lap (f : V → Int) (x : V) : Int := tot G.vs fun y => adj G x y * (f x - f y)

/-- Result of firing an integer vector f from divisor D. -/
def fire (D f : V → Int) : Divisor V := fun x => D x - lap G f x

/-- Baker-Norine rank at least one. -/
def RankOne (D : Divisor V) : Prop :=
  ∀ x, ∃ f : V → Int, Effective (fire G D f) ∧ 0 < fire G D f x

/-- Degrees realized by effective rank-at-least-one divisors. -/
def attainable (m : Int) : Prop := ∃ D, Effective D ∧ RankOne G D ∧ deg G D = m

/-- Cardinality of a vertex subset. -/
noncomputable def size (A : Side V) : Int := tot G.vs fun x => bit (A x)

/-- Edge-cut size between A and its complement. -/
noncomputable def cut (A : Side V) : Int :=
  tot G.vs fun x => tot G.vs fun y => bit (A x) * adj G x y * bit (¬ A y)

/-- Twice the number of edges induced inside A. -/
noncomputable def twoE (A : Side V) : Int :=
  tot G.vs fun x => tot G.vs fun y => bit (A x) * adj G x y * bit (A y)

/-- An egg: nonempty connected vertex subset. -/
def Egg (C : Side V) : Prop :=
  (∃ x, C x) ∧ ∀ A : Side V, meets C A → meets C (outside A) →
    ∃ x y, C x ∧ C y ∧ A x ∧ ¬ A y ∧ G.edge x y = true

/-- A scramble: a finite list of eggs. -/
def Scramble (S : List (Side V)) : Prop := ∀ C ∈ S, Egg G C

/-- Hitting set predicate for a scramble. -/
def Hits (S : List (Side V)) (A : Side V) : Prop := ∀ C ∈ S, meets C A

/-- Egg-cut predicate: both A and its complement contain a whole egg. -/
def Splits (S : List (Side V)) (A : Side V) : Prop :=
  (∃ C ∈ S, inside C A) ∧ (∃ C ∈ S, inside C (outside A))

/-- Hitting-number lower bound. -/
def hitGE (S : List (Side V)) (t : Int) : Prop := ∀ A, Hits S A → t ≤ size G A

/-- Egg-cut lower bound. -/
def eggGE (S : List (Side V)) (t : Int) : Prop := ∀ A, Splits S A → t ≤ cut G A

/-- Scramble order lower bound. -/
def orderGE (S : List (Side V)) (t : Int) : Prop := hitGE G S t ∧ eggGE G S t

/-- Existence of a scramble of order at least t. -/
def feasible (t : Int) : Prop := ∃ S, Scramble G S ∧ orderGE G S t

/-- Least integer satisfying P (default 0; attainment is proved before use). -/
noncomputable def leastVal (P : Int → Prop) : Int := by
  classical
  exact if h : ∃ a, P a ∧ ∀ b, P b → a ≤ b then Classical.choose h else 0

/-- Divisorial gonality of G. -/
noncomputable def dgon : Int := leastVal (attainable G)

/-- Scramble number of G. -/
noncomputable def sn : Int := -leastVal (fun m => feasible G (-m))

/-- Uniform edge scramble: every adjacent pair forms a 2-vertex egg. -/
def edgeEggs : List (Side V) :=
  G.vs.flatMap fun x => (G.vs.filter (G.edge x)).map fun y z => z = x ∨ z = y

/-- Uniform 2-star scramble: every 3-vertex path/2-star {x, y, z} centered at x. -/
def star2Eggs [DecidableEq V] (G : Graph V) : List (Side V) :=
  G.vs.flatMap fun x =>
    (G.vs.filter (G.edge x)).flatMap fun y =>
      (G.vs.filter (fun z => G.edge x z && decide (y ≠ z))).map
        fun z w => w = x ∨ w = y ∨ w = z

/-- Two-element subsets of Fin n, encoded as strictly increasing pairs. -/
abbrev PairV (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

/-- Three-element subsets of Fin n, encoded as strictly increasing triples. -/
abbrev TripleV (n : Nat) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Membership of a ground element in a 2-subset. -/
def pHas {n : Nat} (p : PairV n) (i : Fin n) : Prop := i = p.val.1 ∨ i = p.val.2

/-- Membership of a ground element in a 3-subset. -/
def has1 {n : Nat} (x : TripleV n) (i : Fin n) : Prop :=
  i = x.val.1 ∨ i = x.val.2.1 ∨ i = x.val.2.2

/-- Containment of a 2-subset inside a 3-subset. -/
def has2 {n : Nat} (x : TripleV n) (p : PairV n) : Prop :=
  has1 x p.val.1 ∧ has1 x p.val.2

/-- Disjointness of two 3-subsets. -/
def disj3 {n : Nat} (x y : TripleV n) : Bool :=
  decide (x.val.1 ≠ y.val.1 ∧ x.val.1 ≠ y.val.2.1 ∧ x.val.1 ≠ y.val.2.2 ∧
          x.val.2.1 ≠ y.val.1 ∧ x.val.2.1 ≠ y.val.2.1 ∧ x.val.2.1 ≠ y.val.2.2 ∧
          x.val.2.2 ≠ y.val.1 ∧ x.val.2.2 ≠ y.val.2.1 ∧ x.val.2.2 ≠ y.val.2.2)

/-- Ordered 2-grid on Fin n. -/
def grid2 (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (Prod.mk i)

/-- Enumeration of all 2-subsets of Fin n. -/
def pairs (n : Nat) : List (PairV n) :=
  ((grid2 n).filter (fun p => decide (p.1 < p.2))).pmap
    (fun p h => (⟨p, h⟩ : PairV n))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

/-- Ordered 3-grid on Fin n. -/
def grid3 (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => (i, j, k)

/-- Enumeration of all 3-subsets of Fin n. -/
def triples (n : Nat) : List (TripleV n) :=
  ((grid3 n).filter (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2))).pmap
    (fun t h => (⟨t, h⟩ : TripleV n))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem pairs_full {n : Nat} (p : PairV n) : p ∈ pairs n := by
  apply List.mem_pmap.mpr
  refine ⟨p.val, List.mem_filter.mpr ⟨?_, decide_eq_true p.property⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨_, List.mem_finRange p.val.1,
    List.mem_map.mpr ⟨_, List.mem_finRange p.val.2, rfl⟩⟩

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  have hg : (grid2 n).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange n).imp fun h e => h (congrArg Prod.snd e)
    · apply (List.nodup_finRange n).imp
      intro i j h x hx y hy e
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact h (congrArg Prod.fst e)
  apply (List.pairwise_pmap _).mpr
  apply (hg.filter _).imp
  intro x y h _ _ e
  exact h (congrArg Subtype.val e)

theorem triples_full {n : Nat} (x : TripleV n) : x ∈ triples n := by
  apply List.mem_pmap.mpr
  refine ⟨x.val, List.mem_filter.mpr ⟨?_, decide_eq_true x.property⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨_, List.mem_finRange x.val.1,
    List.mem_flatMap.mpr ⟨_, List.mem_finRange x.val.2.1,
      List.mem_map.mpr ⟨_, List.mem_finRange x.val.2.2, rfl⟩⟩⟩

theorem triples_nodup (n : Nat) : (triples n).Nodup := by
  have hinner (i : Fin n) :
      ((List.finRange n).flatMap fun j => (List.finRange n).map fun k => (i, j, k)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange n).imp fun h e => h (congrArg (fun t => t.2.2) e)
    · apply (List.nodup_finRange n).imp
      intro j1 j2 h x hx y hy e
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact h (congrArg (fun t => t.2.1) e)
  have hg : (grid3 n).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _; exact hinner i
    · apply (List.nodup_finRange n).imp
      intro i1 i2 h x hx y hy e
      obtain ⟨j1, _, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨j2, _, hy'⟩ := List.mem_flatMap.mp hy
      obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hy'
      exact h (congrArg Prod.fst e)
  apply (List.pairwise_pmap _).mpr
  apply (hg.filter _).imp
  intro x y h _ _ e
  exact h (congrArg Subtype.val e)

/-- The 3-subset Kneser graph KG(n, 3). -/
def KG3 (n : Nat) : Graph (TripleV n) where
  vs := triples n
  nodup := triples_nodup n
  full := triples_full
  edge := disj3
  symm := by
    intro x y
    apply Bool.eq_iff_iff.mpr
    unfold disj3
    rw [decide_eq_true_iff, decide_eq_true_iff]
    constructor <;> intro h
    · exact ⟨Ne.symm h.1, Ne.symm h.2.2.2.1, Ne.symm h.2.2.2.2.2.2.1,
             Ne.symm h.2.1, Ne.symm h.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.1,
             Ne.symm h.2.2.1, Ne.symm h.2.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.2⟩
    · exact ⟨Ne.symm h.1, Ne.symm h.2.2.2.1, Ne.symm h.2.2.2.2.2.2.1,
             Ne.symm h.2.1, Ne.symm h.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.1,
             Ne.symm h.2.2.1, Ne.symm h.2.2.2.2.2.1, Ne.symm h.2.2.2.2.2.2.2.2⟩
  loop := by
    intro x
    simp [disj3]

/-- Binomial coefficient m choose 2 over Int. -/
def choose2 (m : Nat) : Int := (m : Int) * ((m : Int) - 1) / 2

/-- Binomial coefficient m choose 3 over Int. -/
def choose3 (m : Nat) : Int := (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) / 6

/-- Number of 3-subsets in A containing ground element i. -/
noncomputable def inc1 {n : Nat} (A : Side (TripleV n)) (i : Fin n) : Int :=
  size (KG3 n) (fun x => A x ∧ has1 x i)

/-- Number of 3-subsets in A containing 2-subset p. -/
noncomputable def inc2 {n : Nat} (A : Side (TripleV n)) (p : PairV n) : Int :=
  size (KG3 n) (fun x => A x ∧ has2 x p)

end Kneser3
