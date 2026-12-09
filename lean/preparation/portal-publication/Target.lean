import Mathlib

-- Source (proof of cor:antidiagonallcm): zero-diagonal array with arbitrary rational
-- first-superdiagonal seeds w_m = V(m,m+1), and V(m,n) = V(m,n-1) + V(m+1,n-1)
-- for n ≥ m+2. Encoded as TV(m,d) = V(m,m+d).
def seededT (w : ℕ → ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 0
  | m, 1 => w m
  | m, d + 2 => seededT w m (d + 1) + seededT w (m + 1) d

-- Abstract: "An integer triangular transformation determines antidiagonal denominator
-- lcms for arbitrary rational seeds": for s ≥ 1 and h = ⌊(s+1)/2⌋, an integer clears
-- all denominators on the strict upper antidiagonal m + n = s exactly when it clears
-- w_0, ..., w_{h-1}.
def wishpool_target_prop : Prop :=
  ∀ (w : ℕ → ℚ) (s : ℕ), 1 ≤ s → ∀ N : ℤ,
    (∀ m ∈ (Finset.range (s + 1)).filter (fun m => m < s - m),
        ∃ z : ℤ, (N : ℚ) * seededT w m ((s - m) - m) = (z : ℚ)) ↔
    (∀ m ∈ Finset.range ((s + 1) / 2), ∃ z : ℤ, (N : ℚ) * w m = (z : ℚ))
