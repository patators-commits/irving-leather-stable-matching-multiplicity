module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace StableMarriage

structure Profile (n : ℕ) where
  manRank : Fin n → Equiv.Perm (Fin n)
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

instance {n : ℕ} : Fintype (Profile n) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.manRank, p.womanRank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

abbrev Matching (n : ℕ) := Equiv.Perm (Fin n)

def IsBlockingPair {n : ℕ} (p : Profile n) (μ : Matching n) (m w : Fin n) : Prop :=
  μ m ≠ w ∧
    p.manRank m w < p.manRank m (μ m) ∧
      p.womanRank w m < p.womanRank w (μ.symm w)

def IsStable {n : ℕ} (p : Profile n) (μ : Matching n) : Prop :=
  ∀ m w, ¬ IsBlockingPair p μ m w

noncomputable def numStableMatchings {n : ℕ} (p : Profile n) : ℕ := by
  classical
  exact Fintype.card {μ : Matching n // IsStable p μ}

end StableMarriage

namespace IrvingLeather

noncomputable def maxStableMatchings (n : ℕ) : ℕ :=
  Finset.univ.sup (fun p : StableMarriage.Profile n ↦ StableMarriage.numStableMatchings p)

def irvingLeatherCount : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 3 * irvingLeatherCount (k + 1) ^ 2 - 2 * irvingLeatherCount k ^ 4

end IrvingLeather

namespace Stage3Shunt

open StableMarriage

def finSum : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f =>
      finSum m (fun i : Fin m => f ⟨i.val, by have := i.isLt; omega⟩) +
        f ⟨m, by omega⟩

def dyadicXor : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y => ((x + y) % 2) + 2 * dyadicXor k (x / 2) (y / 2)

noncomputable def dyadicBlock {k : ℕ} (p : Profile (2 ^ k)) (r : ℕ)
    (m w : Fin (2 ^ k)) : Finset (Fin (2 ^ k)) :=
  (Finset.univ : Finset (Fin (2 ^ k))).filter
    (fun w' => (p.manRank m w').val / (2 ^ r) = (p.manRank m w).val / (2 ^ r))

noncomputable def flagBlocks {k : ℕ} (p : Profile (2 ^ k)) (r : ℕ) :
    Finset (Finset (Fin (2 ^ k))) :=
  (Finset.univ : Finset (Fin (2 ^ k) × Fin (2 ^ k))).image
    (fun mw => dyadicBlock p r mw.1 mw.2)

structure Anchor (k : ℕ) where
  oppDef : ℕ
  cayleyDef : ℕ
  flagCounts : Fin (k + 1) → ℕ

def defectOfAnchor {k : ℕ} (a : Anchor k) : ℕ :=
  a.oppDef + a.cayleyDef + finSum (k + 1) (fun r => a.flagCounts r - 2 ^ (k - r.val))

end Stage3Shunt

namespace IrvingLeather

open StableMarriage

theorem pow_two_mass_lower (k : ℕ) :
    2 ^ k ≤ maxStableMatchings (2 ^ k) := by
  sorry

theorem irving_leather_pow_two_lower_small (k : ℕ) (hk : k ≤ 1) :
    maxStableMatchings (2 ^ k) = irvingLeatherCount k := by
  sorry

end IrvingLeather
