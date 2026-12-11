import Target

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

private theorem sum_factorPairs (X : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), f d m =
      ∑ k ∈ Icc 1 X, ∑ dm ∈ k.divisorsAntidiagonal, f dm.1 dm.2 := by
  rw [Finset.sum_sigma' (Icc 1 X) (fun d => Icc 1 (X / d)) f,
    Finset.sum_sigma' (Icc 1 X) Nat.divisorsAntidiagonal (fun _ dm => f dm.1 dm.2)]
  refine Finset.sum_bij (fun dm _ => ⟨dm.1 * dm.2, (dm.1, dm.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, m⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    have hd : 0 < d := h.1.1
    have hm : 0 < m := h.2.1
    have hmul : d * m ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp h.2.2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hm, hmul⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd hm).ne'⟩⟩
  · rintro ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ h
    have hprod : (d₁, m₁) = (d₂, m₂) :=
      congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2) h
    cases hprod
    rfl
  · rintro ⟨k, ⟨d, m⟩⟩ h
    obtain ⟨hk, hdm⟩ := Finset.mem_sigma.mp h
    have ⟨he, hne⟩ : d * m = k ∧ k ≠ 0 := Nat.mem_divisorsAntidiagonal.mp hdm
    change d * m = k at he
    change k ≠ 0 at hne
    change k ∈ Icc 1 X at hk
    subst k
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    have hX := (Finset.mem_Icc.mp hk).2
    refine ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd, ?_⟩,
      Finset.mem_Icc.mpr ⟨hm, ?_⟩⟩, rfl⟩
    · exact le_trans (Nat.le_mul_of_pos_right _ hm) hX
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hX)
  · intro dm _
    rfl

private theorem moebius_mul_pointwise (d m : ℕ) :
    μ d * μ (d * m) = if μ d ≠ 0 ∧ Nat.Coprime m d then μ m else 0 := by
  by_cases hd : μ d = 0
  · simp [hd]
  · have hs := moebius_ne_zero_iff_squarefree.mp hd
    by_cases h : Nat.Coprime m d
    · have hμ := isMultiplicative_moebius.map_mul_of_coprime h.symm
      have hsq := moebius_sq_eq_one_of_squarefree hs
      rw [hμ, ← mul_assoc, ← pow_two, hsq]
      simp [hd, h]
    · have hz := moebius_eq_zero_of_not_squarefree
        (fun hh : Squarefree (d * m) => h (Nat.coprime_of_squarefree_mul hh).symm)
      simp [hz, h]

private theorem moebius_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

private def smoothIndicator (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun q => if q ≠ 0 ∧ morkenRad q ∣ n then 1 else 0, by simp⟩

private def coprimeMoebius (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun k => if k.Coprime n then μ k else 0, by simp⟩

private theorem smoothIndicator_apply {n q : ℕ} (hq : q ≠ 0) :
    smoothIndicator n q = if morkenRad q ∣ n then 1 else 0 := by
  simp [smoothIndicator, hq]

private theorem smoothIndicator_mult {n : ℕ} (hn : n ≠ 0) :
    (smoothIndicator n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [smoothIndicator, morkenRad], ?_⟩
  intro a b ha hb _
  rw [smoothIndicator_apply (mul_ne_zero ha hb), smoothIndicator_apply ha,
    smoothIndicator_apply hb]
  have hm : morkenRad (a * b) ∣ n ↔ morkenRad a ∣ n ∧ morkenRad b ∣ n := by
    unfold morkenRad
    rw [Nat.prod_primeFactors_dvd_iff hn, Nat.prod_primeFactors_dvd_iff hn,
      Nat.prod_primeFactors_dvd_iff hn, Nat.primeFactors_mul ha hb, Finset.union_subset_iff]
  by_cases ha' : morkenRad a ∣ n <;> by_cases hb' : morkenRad b ∣ n <;> simp [hm, ha', hb']

private theorem coprimeMoebius_mult (n : ℕ) : (coprimeMoebius n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [coprimeMoebius], ?_⟩
  intro a b _ _ hab
  change (if (a * b).Coprime n then μ (a * b) else 0) =
    (if a.Coprime n then μ a else 0) * (if b.Coprime n then μ b else 0)
  by_cases ha : a.Coprime n
  · by_cases hb : b.Coprime n
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩), ite_eq_left ha,
        ite_eq_left hb, isMultiplicative_moebius.map_mul_of_coprime hab]
    · rw [ite_eq_right (fun h => hb (Nat.coprime_mul_iff_left.mp h).2), ite_eq_right hb, mul_zero]
  · rw [ite_eq_right (fun h => ha (Nat.coprime_mul_iff_left.mp h).1), ite_eq_right ha, zero_mul]

private theorem radical_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    morkenRad (p ^ k) = p := by
  simp [morkenRad, Nat.primeFactors_prime_pow hk hp]

private theorem smoothConvolution {n : ℕ} (hn : n ≠ 0) :
    smoothIndicator n * μ = coprimeMoebius n := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((smoothIndicator_mult hn).mul isMultiplicative_moebius) _ (coprimeMoebius_mult n)).mpr
  intro p k hp
  by_cases hk : k = 0
  · rw [hk, pow_zero, ArithmeticFunction.mul_apply_one]
    simp [smoothIndicator, coprimeMoebius, morkenRad]
  have hpn : p.Coprime n ↔ ¬ p ∣ n := hp.coprime_iff_not_dvd
  have hpow : (p ^ k).Coprime n ↔ ¬ p ∣ n :=
    (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk) p n).trans hpn
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => smoothIndicator n d * μ m)]
  change ∑ d ∈ (p ^ k).divisors, smoothIndicator n d * μ (p ^ k / d) =
    if (p ^ k).Coprime n then μ (p ^ k) else 0
  by_cases hdvd : p ∣ n
  · have hall (d : ℕ) (hd : d ∈ (p ^ k).divisors) : smoothIndicator n d = 1 := by
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      by_cases hj : j = 0
      · simp [hj, smoothIndicator, morkenRad]
      · rw [smoothIndicator_apply (pow_ne_zero _ hp.ne_zero), radical_prime_power hp hj,
          ite_eq_left hdvd]
    rw [ite_eq_right (by simpa only [hpow, not_not] using hdvd)]
    calc
      _ = ∑ d ∈ (p ^ k).divisors, μ (p ^ k / d) :=
        Finset.sum_congr rfl fun d hd => by rw [hall d hd, one_mul]
      _ = 0 := by
        rw [Nat.sum_div_divisors, moebius_divisor_sum]
        simp [hp.one_lt.ne', hk]
  · have h1 : 1 ∈ (p ^ k).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero _ hp.ne_zero⟩
    rw [ite_eq_left (hpow.mpr hdvd), Finset.sum_eq_single_of_mem 1 h1]
    · simp [smoothIndicator, morkenRad]
    · intro d hd hd1
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      have hj : j ≠ 0 := fun h => hd1 (by simp [h])
      rw [smoothIndicator_apply (pow_ne_zero _ hp.ne_zero), radical_prime_power hp hj,
        ite_eq_right hdvd, zero_mul]

private theorem sum_coprimeMoebius (n X : ℕ) :
    morkenC n X = ∑ k ∈ Icc 1 X, coprimeMoebius n k := by
  simp only [morkenC, Finset.sum_filter, coprimeMoebius, ArithmeticFunction.coe_mk]

private theorem firstIdentity (n X : ℕ) (hn : n ≠ 0) :
    morkenC n X =
      ∑ d ∈ n.divisors.filter (fun d => μ d ≠ 0), morkenC d (X / d) := by
  symm
  simp only [morkenC, Finset.sum_filter]
  have houter :
      ∑ d ∈ n.divisors, (if μ d ≠ 0 then
        ∑ m ∈ Icc 1 (X / d), (if m.Coprime d then μ m else 0) else 0) =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), (if d ∣ n then μ d * μ (d * m) else 0) := by
    have hterm (d : ℕ) : (if μ d ≠ 0 then
        ∑ m ∈ Icc 1 (X / d), (if m.Coprime d then μ m else 0) else 0) =
        ∑ m ∈ Icc 1 (X / d), μ d * μ (d * m) := by
      rw [show (∑ m ∈ Icc 1 (X / d), μ d * μ (d * m)) =
        ∑ m ∈ Icc 1 (X / d), (if μ d ≠ 0 ∧ m.Coprime d then μ m else 0) by
        exact Finset.sum_congr rfl fun m _ => moebius_mul_pointwise d m]
      by_cases h : μ d = 0 <;> simp [h]
    simp_rw [hterm]
    let F (d : ℕ) := ∑ m ∈ Icc 1 (X / d), μ d * μ (d * m)
    have hnd : ∑ d ∈ n.divisors, F d = ∑ d ∈ n.divisors.filter (fun d => d ≤ X), F d := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hd'
      have hbig : X < d := lt_of_not_ge (fun h => hd' (Finset.mem_filter.mpr ⟨hd, h⟩))
      simp [F, Nat.div_eq_of_lt hbig]
    rw [show n.divisors.filter (fun d => d ≤ X) = (Icc 1 X).filter (fun d => d ∣ n) by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hd, _⟩, hX⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), hX⟩, hd⟩,
        fun ⟨⟨_, hX⟩, hd⟩ => ⟨⟨hd, hn⟩, hX⟩⟩] at hnd
    rw [Finset.sum_filter] at hnd
    change (∑ d ∈ n.divisors, F d) = _
    rw [hnd]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ n <;> simp [F, hd]
  rw [houter, sum_factorPairs]
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt (show 0 < k from (Finset.mem_Icc.mp hk).1)
  rw [Nat.sum_divisorsAntidiagonal (fun d m => if d ∣ n then μ d * μ (d*m) else 0)]
  have hs : (Nat.divisors k).filter (fun d => d ∣ n) = (k.gcd n).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hk0 (Nat.gcd_dvd_left k n)]
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hab :
      ∑ d ∈ k.divisors, (if d ∣ n then μ d * μ (d * (k / d)) else 0) =
      ∑ d ∈ k.divisors, (if d ∣ n then μ d * μ k else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [hab, ← Finset.sum_filter, hs, ← Finset.sum_mul, moebius_divisor_sum]
  by_cases h : k.Coprime n <;> simp [h]

private theorem secondIdentity (n X : ℕ) (hn : n ≠ 0) :
    morkenC n X = ∑ q ∈ (Icc 1 X).filter (fun q => morkenRad q ∣ n), morkenM (X / q) := by
  rw [sum_coprimeMoebius, ← smoothConvolution hn]
  simp_rw [ArithmeticFunction.mul_apply]
  rw [← sum_factorPairs X (fun q m => smoothIndicator n q * μ m)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have hq0 : q ≠ 0 := by
    have := (Finset.mem_Icc.mp hq).1
    omega
  rw [smoothIndicator_apply hq0]
  by_cases h : morkenRad q ∣ n <;> simp [h, morkenM]

theorem wishpool_solution : wishpool_target_prop := by
  intro n X hn
  have hn' : n ≠ 0 := by omega
  exact ⟨firstIdentity n X hn', secondIdentity n X hn'⟩
