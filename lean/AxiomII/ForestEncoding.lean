import LogNarayana.Definitions

open scoped BigOperators

namespace AxiomII

/-- The (bounded) direct children of a vertex. -/
noncomputable def children (N : ℕ) (par : ℕ → Option ℕ) (v : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun u => par u = some v)

/-- A role-and-height certificate for a forest matching of cardinality k. -/
structure ForestEncoding (N : ℕ) (par : ℕ → Option ℕ) (L : Finset ℕ) (k : ℕ) where
  openAt : ℕ → ℕ
  closeAt : ℕ → ℕ
  idleAt : ℕ → ℕ
  height : ℕ → ℕ
  oneHot : ∀ v ∈ Finset.Icc 1 N, openAt v + closeAt v + idleAt v = 1
  markedOpen : ∀ v ∈ L, openAt v = 1
  heightBound : ∀ v ∈ Finset.Icc 1 N, height v ≤ N
  balance : ∀ v ∈ Finset.Icc 1 N,
    height v + closeAt v = openAt v + ∑ u ∈ children N par v, height u
  rootZero : ∀ v ∈ Finset.Icc 1 N, par v = none → height v = 0
  grade : (∑ v ∈ Finset.Icc 1 N, (idleAt v : ℤ)) = (N : ℤ) - 2 * (k : ℤ)
  outsideZero : ∀ v ∉ Finset.Icc 1 N,
    openAt v = 0 ∧ closeAt v = 0 ∧ idleAt v = 0 ∧ height v = 0

end AxiomII
