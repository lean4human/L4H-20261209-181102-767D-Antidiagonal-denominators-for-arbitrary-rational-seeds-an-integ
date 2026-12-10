import Target

private def Clears (N : ℤ) (x : ℚ) : Prop :=
  ∃ z : ℤ, (N : ℚ) * x = (z : ℚ)

private theorem clears_zero (N : ℤ) : Clears N 0 :=
  ⟨0, by simp⟩

private theorem clears_add {N : ℤ} {x y : ℚ}
    (hx : Clears N x) (hy : Clears N y) : Clears N (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [mul_add, ha, hb, Int.cast_add]⟩

private theorem clears_sub {N : ℤ} {x y : ℚ}
    (hx : Clears N x) (hy : Clears N y) : Clears N (x - y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by rw [mul_sub, ha, hb, Int.cast_sub]⟩

-- Every entry uses only the seeds in the indicated interval.
private theorem clears_entry (N : ℤ) (w : ℕ → ℚ) (m d : ℕ)
    (h : ∀ i, m ≤ i → i < m + (d + 1) / 2 → Clears N (w i)) :
    Clears N (seededT w m d) := by
  induction d using Nat.strong_induction_on generalizing m with
  | h d ih =>
    rcases d with _ | _ | d
    · simpa only [seededT] using clears_zero N
    · simpa only [seededT] using h m (by omega) (by omega)
    · rw [seededT]
      apply clears_add
      · exact ih (d + 1) (by omega) m (fun i hi hj => h i hi (by omega))
      · exact ih d (by omega) (m + 1) (fun i hi hj => h i (by omega) (by omega))

-- For a positive gap, the coefficient of the initial seed is one.
private theorem clears_tail (N : ℤ) (w : ℕ → ℚ) (m d : ℕ) (hd : 0 < d)
    (h : ∀ i, m < i → i < m + (d + 1) / 2 → Clears N (w i)) :
    Clears N (seededT w m d - w m) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | _ | d
    · omega
    · simpa only [seededT, sub_self] using clears_zero N
    · rw [seededT, show seededT w m (d + 1) + seededT w (m + 1) d - w m =
          (seededT w m (d + 1) - w m) + seededT w (m + 1) d by ring]
      apply clears_add
      · exact ih (d + 1) (by omega) (by omega) (fun i hi hj => h i hi (by omega))
      · exact clears_entry N w (m + 1) d (fun i hi hj => h i (by omega) (by omega))

theorem wishpool_solution : wishpool_target_prop := by
  intro w s hs N
  let h := (s + 1) / 2
  constructor
  · intro ha
    have recover : ∀ t m : ℕ, h - m = t → m < h → Clears N (w m) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro m ht hm
        have hpos : m < s - m := by omega
        have hmAnt : m ∈ (Finset.range (s + 1)).filter (fun m => m < s - m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos⟩
        have hentry : Clears N (seededT w m ((s - m) - m)) := ha m hmAnt
        have htail : Clears N (seededT w m ((s - m) - m) - w m) := by
          apply clears_tail N w m ((s - m) - m) (by omega)
          intro i hi hj
          exact ih (h - i) (by omega) i rfl (by omega)
        have hseed := clears_sub hentry htail
        rwa [sub_sub_cancel] at hseed
    intro m hm
    exact recover (h - m) m rfl (Finset.mem_range.mp hm)
  · intro hseed m hm
    have hpos := (Finset.mem_filter.mp hm).2
    apply clears_entry N w m ((s - m) - m)
    intro i hi hj
    exact hseed i (Finset.mem_range.mpr (by omega))
