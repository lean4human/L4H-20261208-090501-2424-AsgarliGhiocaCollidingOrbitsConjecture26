import Target

open Polynomial

universe u

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Ground := ULift.{u} (RatFunc (ZMod 2))
private abbrev Base := AlgebraicClosure Ground.{u}
private abbrev K := AlgebraicClosure Base.{u}

private noncomputable def t : Base.{u} := algebraMap Ground Base (ULift.up RatFunc.X)
private noncomputable def τ : K.{u} := algebraMap Base K t

private theorem transcendental_t : Transcendental (ZMod 2) t.{u} := by
  apply (transcendental_algebraMap_iff (algebraMap Ground.{u} Base.{u}).injective).2
  change Transcendental (ZMod 2) (algebraMap (RatFunc (ZMod 2)) Ground.{u} RatFunc.X)
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod 2)) Ground.{u}).injective).2
    RatFunc.transcendental_X

private theorem transcendental_τ : Transcendental (ZMod 2) τ.{u} :=
  (transcendental_algebraMap_iff (algebraMap Base K).injective).2 transcendental_t

private noncomputable def shift : Base.{u}[X] := C t + X
private noncomputable def c : Fin (2 - 1) → Base.{u}[X] := fun _ => shift - shift ^ 2
private noncomputable def start (a : ℕ) : Base.{u}[X] := shift + X ^ a

private noncomputable def F : K.{u} → K.{u} → K.{u} := Collision26.family 2 c
private noncomputable def S (a : ℕ) : K.{u} → K.{u} := Collision26.markedValue (start a)
private noncomputable def s (parameter : K.{u}) : K.{u} := τ + parameter

private theorem section_start (a : ℕ) (parameter : K.{u}) : S a parameter = s parameter + parameter ^ a := by
  simp [S, start, Collision26.markedValue, shift, s, τ]

private theorem family_apply (parameter x : K.{u}) : F parameter x = x ^ 2 + (s parameter - s parameter ^ 2) := by
  have hsum : (∑ i : Fin (2 - 1), Collision26.markedValue (c i) parameter * x ^ (i : ℕ)) =
      Collision26.markedValue (c 0) parameter := by simp
  unfold F Collision26.family
  rw [hsum]
  simp [Collision26.markedValue, c, shift, s, τ]

private theorem step_translate (parameter x : K.{u}) :
    F parameter (s parameter + x) = s parameter + x ^ 2 := by
  rw [family_apply, add_pow_char (s parameter) x 2]
  ring

private theorem iterate_translate (parameter x : K.{u}) (n : ℕ) :
    (F parameter)^[n] (s parameter + x) = s parameter + x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_translate, ← pow_mul, pow_succ]

private theorem iterate_start (a n : ℕ) (parameter : K.{u}) :
    (F parameter)^[n] (S a parameter) = s parameter + parameter ^ (a * 2 ^ n) := by
  rw [section_start, iterate_translate, pow_mul]

private theorem injective_powers (x : K.{u}) (hx : Transcendental (ZMod 2) x) :
    Function.Injective (fun i : ℕ => x ^ i) := by
  intro m n h
  have he : (aeval x : (ZMod 2)[X] →ₐ[ZMod 2] K.{u}) (X ^ m) = (aeval x : (ZMod 2)[X] →ₐ[ZMod 2] K.{u}) (X ^ n) := by
    simpa using h
  have hp : (X : (ZMod 2)[X]) ^ m = X ^ n :=
    transcendental_iff_injective.mp hx he
  simpa using congrArg Polynomial.natDegree hp

private theorem root_order_injective :
    Function.Injective (fun n : ℕ => 5 * 2 ^ (n + 1) - 3) := by
  apply StrictMono.injective
  intro i j hij
  have hpow : 2 ^ (i + 1) < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hi : 0 < 2 ^ (i + 1) := by positivity
  dsimp
  omega

private theorem infinitely_many_parameters :
    Set.Infinite {parameter : K.{u} | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (F parameter)^[m] (S 3 parameter) = S 3 parameter ∧ (F parameter)^[n] (S 5 parameter) = S 3 parameter} := by
  let N : ℕ → ℕ := fun n => 5 * 2 ^ (n + 1) - 3
  have Nodd (n : ℕ) : ¬ 2 ∣ N n := by
    have hpow : 0 < 2 ^ n := by positivity
    simp only [N, pow_succ]
    omega
  have Npos (n : ℕ) : 0 < N n := by
    by_contra! h
    exact Nodd n (by simp [Nat.eq_zero_of_le_zero h])
  have roots (n : ℕ) : ∃ x : K.{u}, IsPrimitiveRoot x (N n) := by
    have : NeZero (N n : K.{u}) := ⟨fun h => Nodd n ((CharP.cast_eq_zero_iff K.{u} 2 (N n)).mp h)⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot K.{u} (N n)
  choose root hroot using roots
  have hinj : Function.Injective root := by
    intro i j hij
    apply root_order_injective
    exact (hroot i).unique (hij.symm ▸ hroot j)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro parameter ⟨n, rfl⟩
  have hcop : Nat.Coprime 2 (N n) := (Nat.prime_two.coprime_iff_not_dvd).2 (Nodd n)
  have hmod : 2 ^ (N n).totient ≡ 1 [MOD N n] := Nat.ModEq.pow_totient hcop
  have hfirst : root n ^ (3 * 2 ^ (N n).totient) = root n ^ 3 := by
    exact pow_eq_pow_of_modEq (by simpa using hmod.mul_left 3) (hroot n).pow_eq_one
  have hsecond : root n ^ (5 * 2 ^ (n + 1)) = root n ^ 3 := by
    have hpow : 0 < 2 ^ (n + 1) := by positivity
    have hsum : 5 * 2 ^ (n + 1) = N n + 3 := by dsimp [N]; omega
    rw [hsum, pow_add, (hroot n).pow_eq_one, one_mul]
  refine ⟨(N n).totient, n + 1, Nat.totient_pos.mpr (Npos n), by omega, ?_, ?_⟩
  · rw [iterate_start, section_start, hfirst]
  · rw [iterate_start, section_start, hsecond]

/-- The Frobenius orbit of a transcendental input forces a polynomial identity. -/
private theorem divides_exponent_of_commuting (H : K.{u}[X]) {k A B : ℕ} (hk : 0 < k)
    (hcomm : ∀ x : K.{u}, H.eval (x ^ (2 ^ k)) = H.eval x ^ (2 ^ k))
    (hval : H.eval (τ ^ A) = τ ^ B) : A ∣ B := by
  let q : ℕ := 2 ^ k
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  have hOrbit (j : ℕ) : H.eval ((τ ^ (q ^ j)) ^ A) = (τ ^ (q ^ j)) ^ B := by
    induction j with
    | zero => simpa using hval
    | succ j ih =>
      rw [pow_succ, pow_mul, pow_right_comm _ q A, pow_right_comm _ q B, hcomm, ih]
  have hinj : Function.Injective (fun j : ℕ => τ ^ (q ^ j)) :=
    (injective_powers τ transcendental_τ).comp
      (pow_right_injective₀ (by omega : 0 < q) hq.ne')
  have hid : H.comp (X ^ A) = X ^ B := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨j, rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_comp, eval_pow, eval_X] using hOrbit j
  have hdeg := congrArg Polynomial.natDegree hid
  simp only [natDegree_comp, natDegree_pow, natDegree_X, mul_one] at hdeg
  exact ⟨H.natDegree, by simpa [Nat.mul_comm] using hdeg.symm⟩

private theorem not_dvd_five_pow (n : ℕ) : ¬ 3 ∣ 5 * 2 ^ n := by
  intro h
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp h with h | h
  · norm_num at h
  · have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow h
    norm_num at this

private theorem not_dvd_three_pow (n : ℕ) : ¬ 5 ∣ 3 * 2 ^ n := by
  intro h
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h | h
  · norm_num at h
  · have := (show Nat.Prime 5 by decide).dvd_of_dvd_pow h
    norm_num at this

private theorem no_commuting_relation (G : K.{u}[X]) {k m n : ℕ} (hk : 0 < k)
    (hc : (F τ)^[k] ∘ G.eval = G.eval ∘ (F τ)^[k]) :
    ¬ ((F τ)^[m] (S 3 τ) = G.eval ((F τ)^[n] (S 5 τ)) ∨
       (F τ)^[m] (S 5 τ) = G.eval ((F τ)^[n] (S 3 τ))) := by
  let H : K.{u}[X] := G.comp (X + C (s τ)) - C (s τ)
  have hH (x : K.{u}) : H.eval x = G.eval (s τ + x) - s τ := by
    simp [H, add_comm]
  have hcomm (x : K.{u}) : H.eval (x ^ (2 ^ k)) = H.eval x ^ (2 ^ k) := by
    have hi := congrFun hc (s τ + x)
    change (F τ)^[k] (G.eval (s τ + x)) = G.eval ((F τ)^[k] (s τ + x)) at hi
    rw [iterate_translate] at hi
    have hg : G.eval (s τ + x) = s τ + H.eval x := by rw [hH]; ring
    rw [hg, iterate_translate] at hi
    rw [hH, ← hi, add_sub_cancel_left]
  intro h
  rcases h with h | h
  · rw [iterate_start, iterate_start] at h
    have hv : H.eval (τ ^ (5 * 2 ^ n)) = τ ^ (3 * 2 ^ m) := by
      rw [hH, ← h, add_sub_cancel_left]
    exact not_dvd_three_pow m (dvd_trans (dvd_mul_right 5 _) (divides_exponent_of_commuting H hk hcomm hv))
  · rw [iterate_start, iterate_start] at h
    have hv : H.eval (τ ^ (3 * 2 ^ n)) = τ ^ (5 * 2 ^ m) := by
      rw [hH, ← h, add_sub_cancel_left]
    exact not_dvd_five_pow m (dvd_trans (dvd_mul_right 3 _) (divides_exponent_of_commuting H hk hcomm hv))

private theorem no_persistent_hit {k : ℕ} (hk : 0 < k) :
    ¬ ((F τ.{u})^[k] (S 3 τ) = S 3 τ ∨ (F τ.{u})^[k] (S 5 τ) = S 3 τ) := by
  have hpow : 1 < 2 ^ k := one_lt_pow₀ (by decide) (by omega)
  intro h
  rcases h with h | h
  · rw [iterate_start, section_start] at h
    have he := injective_powers τ transcendental_τ (add_left_cancel h)
    omega
  · rw [iterate_start, section_start] at h
    have he := injective_powers τ transcendental_τ (add_left_cancel h)
    omega

private theorem no_preperiodic_difference :
    ¬ Collision26.preperiodic (fun x => F τ.{u} x - Collision26.markedValue (c 0) τ)
        (S 5 τ - S 3 τ) := by
  have hd : S 5 τ - S 3 τ = τ ^ 5 - τ ^ 3 := by
    rw [section_start, section_start]
    ring
  have hf : (fun x => F τ x - Collision26.markedValue (c 0) τ) = (fun x => x ^ 2) := by
    funext x
    have hc : Collision26.markedValue (c 0) τ = s τ - s τ ^ 2 := by
      simp [Collision26.markedValue, c, shift, s, τ]
    rw [family_apply, hc, add_sub_cancel_right]
  have htrans : Transcendental (ZMod 2) (τ ^ 5 - τ ^ 3) := by
    let P : (ZMod 2)[X] := X ^ 5 - X ^ 3
    have hdeg : P.natDegree = 5 := by
      unfold P
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_pow, natDegree_X, mul_one]
    have ht := transcendental_τ.aeval_of_transcendental
      (Polynomial.transcendental P (by omega) (by simpa using (show P ≠ 0 by intro h; simp [h] at hdeg)))
    simpa [P] using ht
  rw [hd, hf]
  rintro ⟨r, u, hru, heq⟩
  have hpow (n : ℕ) (x : K.{u}) : (fun y : K.{u} => y ^ 2)^[n] x = x ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]
  change (fun y : K.{u} => y ^ 2)^[r] (τ ^ 5 - τ ^ 3) =
    (fun y : K.{u} => y ^ 2)^[u] (τ ^ 5 - τ ^ 3) at heq
  rw [hpow, hpow] at heq
  have he := injective_powers _ htrans heq
  exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hru)) he

private theorem coefficient_transcendental :
    ¬ Collision26.algebraicCoefficients 2 (c.{u} 0) := by
  intro h
  have h0 := h 0
  have hc : (c 0).coeff 0 = t - t ^ 2 := by
    rw [coeff_zero_eq_eval_zero]
    simp [c, shift]
  rw [hc] at h0
  have ht : Transcendental (ZMod 2) t := transcendental_t
  let P : (ZMod 2)[X] := X - X ^ 2
  have hdeg : P.natDegree = 2 := by
    unfold P
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_pow, natDegree_X, mul_one]
  have ht' := ht.aeval_of_transcendental
    (Polynomial.transcendental P (by omega) (by simpa using (show P ≠ 0 by intro he; simp [he] at hdeg)))
  have hagree : ZMod.algebra Base.{u} 2 = (inferInstance : Algebra (ZMod 2) Base.{u}) :=
    Subsingleton.elim _ _
  change @IsAlgebraic (ZMod 2) Base.{u} _ _ (ZMod.algebra Base.{u} 2) (t - t ^ 2) at h0
  rw [hagree] at h0
  exact ht' (by simpa [P] using h0)

/-- A translated Frobenius family refutes the full four-way implication. -/
theorem wishpool_disproof : ¬ wishpool_target_prop.{u} := by
  intro conjecture
  have h := conjecture Base.{u} 2 2 (by decide) c (start 3) (start 5) (start 3)
    infinitely_many_parameters
  rcases h with h₁ | h₂ | h₃ | h₄
  · obtain ⟨g, k, m, n, hk, h⟩ := h₁
    exact no_commuting_relation (Collision26.specialize g τ) hk (h τ).1 (h τ).2
  · obtain ⟨k, hk, h | h⟩ := h₂
    · exact no_persistent_hit hk (Or.inl (h τ))
    · exact no_persistent_hit hk (Or.inr (h τ))
  · exact no_preperiodic_difference (h₃ τ).2.1
  · exact coefficient_transcendental (h₄.1 0)
