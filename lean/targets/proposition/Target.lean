import Mathlib

open Polynomial

universe u

/-- Evaluate a marked polynomial at a parameter in the fixed algebraic closure. -/
noncomputable def Collision26.markedValue {L : Type u} [Field L]
    (a : L[X]) (parameter : AlgebraicClosure L) : AlgebraicClosure L :=
  a.eval₂ (algebraMap L (AlgebraicClosure L)) parameter

/-- A monic degree-`d` family with vanishing coefficient of degree `d - 1`. -/
noncomputable def Collision26.family {L : Type u} [Field L] (d : ℕ)
    (c : Fin (d - 1) → L[X]) (parameter x : AlgebraicClosure L) : AlgebraicClosure L :=
  x ^ d + ∑ i : Fin (d - 1), Collision26.markedValue (c i) parameter * x ^ (i : ℕ)

/-- Specialize a polynomial in the dynamical variable with polynomial coefficients in the parameter. -/
noncomputable def Collision26.specialize {L : Type u} [Field L] (g : L[X][X])
    (parameter : AlgebraicClosure L) : (AlgebraicClosure L)[X] :=
  g.map (eval₂RingHom (algebraMap L (AlgebraicClosure L)) parameter)

/-- Preperiodicity permits a first repeat at time zero. -/
def Collision26.preperiodic {K : Type*} (F : K → K) (x : K) : Prop :=
  ∃ r s : ℕ, r < s ∧ F^[r] x = F^[s] x

/-- Each coefficient belongs to the algebraic closure of the prime field inside the base field. -/
def Collision26.algebraicCoefficients {L : Type u} [Field L] (p : ℕ) [CharP L p]
    (a : L[X]) : Prop :=
  letI := ZMod.algebra L p
  ∀ i : ℕ, IsAlgebraic (ZMod p) (a.coeff i)

/-- Asgarli–Ghioca, arXiv:2508.06279v2, Conjecture 2.6. -/
def wishpool_target_prop : Prop :=
  ∀ (L : Type u) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (d : ℕ) (hd : 2 ≤ d) (c : Fin (d - 1) → L[X]) (α₁ α₂ β : L[X]),
    let f := Collision26.family d c
    let a₁ := Collision26.markedValue α₁
    let a₂ := Collision26.markedValue α₂
    let b := Collision26.markedValue β
    let f₀ := fun parameter x =>
      f parameter x - Collision26.markedValue (c ⟨0, by omega⟩) parameter
    Set.Infinite {parameter : AlgebraicClosure L |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (f parameter)^[m] (a₁ parameter) = b parameter ∧
        (f parameter)^[n] (a₂ parameter) = b parameter} →
    (∃ (g : L[X][X]) (k m n : ℕ), 0 < k ∧
      ∀ parameter : AlgebraicClosure L,
        let G := (Collision26.specialize g parameter).eval
        (f parameter)^[k] ∘ G = G ∘ (f parameter)^[k] ∧
        ((f parameter)^[m] (a₁ parameter) = G ((f parameter)^[n] (a₂ parameter)) ∨
         (f parameter)^[m] (a₂ parameter) = G ((f parameter)^[n] (a₁ parameter)))) ∨
    (∃ k : ℕ, 0 < k ∧
      ((∀ parameter, (f parameter)^[k] (a₁ parameter) = b parameter) ∨
       (∀ parameter, (f parameter)^[k] (a₂ parameter) = b parameter))) ∨
    (∀ parameter : AlgebraicClosure L,
      (∀ x y, f₀ parameter (x + y) = f₀ parameter x + f₀ parameter y) ∧
      Collision26.preperiodic (f₀ parameter) (a₂ parameter - a₁ parameter) ∧
      Collision26.preperiodic (f₀ parameter) (b parameter - a₁ parameter)) ∨
    ((∀ i, Collision26.algebraicCoefficients p (c i)) ∧
      Collision26.algebraicCoefficients p α₁ ∧
      Collision26.algebraicCoefficients p α₂ ∧
      Collision26.algebraicCoefficients p β)
