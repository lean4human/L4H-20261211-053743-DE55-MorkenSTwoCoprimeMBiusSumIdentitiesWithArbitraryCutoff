import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

-- Source §1: C_n(X) = ∑_{1 ≤ k ≤ X, (k,n)=1} μ(k)
def morkenC (n X : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 X).filter (fun k => Nat.Coprime k n), (μ k : ℤ)

-- Source §1: Mertens function M(X) = ∑_{1 ≤ k ≤ X} μ(k)
def morkenM (X : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 X, (μ k : ℤ)

-- Source §1: rad(n) = ∏_{p ∣ n} p, rad(1) = 1
def morkenRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

def wishpool_target_prop : Prop :=
  ∀ n X : ℕ, 1 ≤ n →
    morkenC n X =
        ∑ d ∈ n.divisors.filter (fun d => (μ d : ℤ) ≠ 0), morkenC d (X / d) ∧
    morkenC n X =
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q => morkenRad q ∣ n), morkenM (X / q)
