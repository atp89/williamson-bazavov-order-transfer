module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Module.Basic

@[expose] public section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-!
# Transferring ordinary two-register Runge–Kutta order

Ordinary tests every smooth finite-dimensional real vector field with a supplied
local solution. The exponential update uses the same coefficients and multiplies
on the left. The action version uses a bounded module action. The global estimates
hold for positive order on a compact time interval with the indicated smoothness
and finite-dimensional state space. J compares derivatives at time zero.
-/
open Filter Topology Set NormedSpace
open scoped ContDiff
namespace W
noncomputable section
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
abbrev Sm (f : E → F) (a : E) := ContDiffAt ℝ ∞ f a

def J (n : ℕ) (x y : ℝ → E) := ∀ i ≤ n, iteratedDeriv i x 0 = iteratedDeriv i y 0
def Sol (f : E → E) (x : ℝ → E) := ∀ᶠ t in 𝓝 0, HasDerivAt x (f (x t)) t
def LocalOrder (p : ℕ) (x y : ℝ → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 b, ‖x t - y t‖ ≤ C * t^(p+1)
def GlobalOrder (p : ℕ) (T : ℝ) (G : ℝ → E → E) (y : ℝ → E) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Icc 0 δ, ∀ n : ℕ, n*h ≤ T →
    ‖(G h)^[n] (y 0) - y (n*h)‖ ≤ K * h^p
variable (U V : ℕ → ℝ)
def rk (f : E → E) (a : E) (t : ℝ) : ℕ → E × E
  | 0 => (a,0)
  | i+1 =>
    let S := rk f a t i
    let d := U i • S.2 + t • f S.1
    (S.1 + V i • d,d)

def pos (f : E → E) (a : E) (i : ℕ) (t : ℝ) := (rk U V f a t i).1
end
def Ordinary (U V : ℕ → ℝ) (s p : ℕ) : Prop :=
  ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (g : T → T) (z : ℝ → T), Sm g (z 0) → Sol g z → LocalOrder p (pos U V g (z 0) s) z
section
variable {p s : ℕ} {U V : ℕ → ℝ}
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {F : A → A} {a : A} {w : ℝ → A} {T : ℝ}
def expRK (U V : ℕ → ℝ) (F : A → A) (a : A) (h : ℝ) : ℕ → A × A
  | 0 => (a,0)
  | i+1 =>
    let S := expRK U V F a h i
    let d := U i • S.2 + h • F S.1
    (exp (V i • d) * S.1,d)
def output (U V : ℕ → ℝ) (F : A → A) (a : A) (s : ℕ) (h : ℝ) :=
  (expRK U V F a h s).1
def step (U V : ℕ → ℝ) (s : ℕ) (F : A → A) (h : ℝ) (a : A) := output U V F a s h

/-- Transfer of the local error bound to a complete real normed algebra. -/
theorem local_order (ord : Ordinary U V s p) (hf : Sm F a)
    (hy : Sol (fun b => F b * b) w) (hy0 : w 0 = a) :
    LocalOrder p (output U V F a s) w :=
  by sorry

/-- Uniform global bound for the multiplicative update. -/
theorem global_order [FiniteDimensional ℝ A] (ord : Ordinary U V s p)
    (hp : 0 < p) (ht : 0 ≤ T) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ w)
    (sol : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, HasDerivAt w (F (w u) * w u) u) :
    GlobalOrder p T (step U V s F) w :=
  by sorry
end
section
variable {A E : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module A E] [IsScalarTower ℝ A E] [IsBoundedSMul A E]
    {F : E → A} {a : E} {U V : ℕ → ℝ} {y : ℝ → E} {s p : ℕ} {T : ℝ}

def actRK (U V : ℕ → ℝ) (F : E → A) (a : E) (h : ℝ) : ℕ → E × A
  | 0 => (a,0)
  | i+1 =>
    let S := actRK U V F a h i
    let d := U i • S.2 + h • F S.1
    (exp (V i • d) • S.1,d)

def act (U V : ℕ → ℝ) (s : ℕ) (F : E → A) (h : ℝ) (a : E) :=
  (actRK U V F a h s).1

/-- Equality of the order-p jets of the action step and the solution. -/
theorem actionJet (ord : Ordinary U V s p) (hf : Sm F a)
    (hy : Sol (fun b => F b • b) y) (hy0 : y 0 = a) :
    J p (fun h => act U V s F h a) y := by
  sorry

/-- Uniform global bound for the action update. -/
theorem action_global [FiniteDimensional ℝ E] (ord : Ordinary U V s p)
    (hp : 0 < p) (ht : 0 ≤ T) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ y)
    (sol : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, HasDerivAt y (F (y u) • y u) u) :
    GlobalOrder p T (act U V s F) y := by
  sorry
end
end
end W
