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

/-! ## Jets -/
section
open Filter Topology
open scoped ContDiff
namespace W
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y z : ℝ → E} {n : ℕ}

abbrev Sm (f : E → F) (a : E) := ContDiffAt ℝ ∞ f a

def J (n : ℕ) (x y : ℝ → E) := ∀ i ≤ n, iteratedDeriv i x 0 = iteratedDeriv i y 0

lemma J.val (h : J n x y) : x 0 = y 0 := by simpa using h 0 (Nat.zero_le _)
lemma J.trans (h : J n x y) (k : J n y z) : J n x z := fun i hi => (h i hi).trans (k i hi)
lemma J.symm (h : J n x y) : J n y x := fun i hi => (h i hi).symm
lemma J.down (h : J (n+1) x y) : J n x y := fun i hi => h i (by omega)
lemma J.next (h : J (n+1) x y) : J n (deriv x) (deriv y) := by
  intro i hi
  simpa only [iteratedDeriv_succ'] using h (i+1) (by omega)
lemma J.make (h : x 0 = y 0) (k : J n (deriv x) (deriv y)) : J (n+1) x y := by
  rintro (_|i) hi
  · simpa using h
  · rw [iteratedDeriv_succ',iteratedDeriv_succ']
    exact k i (by omega)
lemma J.germ (h : x =ᶠ[𝓝 0] y) : J n x y := fun i _ => h.iteratedDeriv_eq i

lemma der (h : Sm x 0) : Sm (deriv x) 0 :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma diff {f : E → F} {a : E} (h : Sm f a) :
    ∀ᶠ u in 𝓝 a, DifferentiableAt ℝ f u :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ ht => ht.differentiableAt one_ne_zero

lemma linearJet (L : E →L[ℝ] F) (hx : Sm x 0) (i : ℕ) :
    iteratedDeriv i (L ∘ x) 0 = L (iteratedDeriv i x 0) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    have hh : deriv (L ∘ x) =ᶠ[𝓝 0] L ∘ deriv x :=
      (diff hx).mono fun t ht => (L.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
    exact (hh.iteratedDeriv_eq i).trans (ih (der hx))

lemma J.pair {a b : ℝ → F} (h : J n x y) (k : J n a b)
    (hx : Sm x 0) (hy : Sm y 0) (ha : Sm a 0) (hb : Sm b 0) :
    J n (fun t => (x t,a t)) (fun t => (y t,b t)) := by
  intro i hi
  apply Prod.ext
  · exact (linearJet (ContinuousLinearMap.fst ℝ E F) (hx.prodMk ha) i).symm.trans
      ((h i hi).trans (linearJet (ContinuousLinearMap.fst ℝ E F) (hy.prodMk hb) i))
  · exact (linearJet (ContinuousLinearMap.snd ℝ E F) (hx.prodMk ha) i).symm.trans
      ((k i hi).trans (linearJet (ContinuousLinearMap.snd ℝ E F) (hy.prodMk hb) i))

def tan (f : E → F) (u : E × E) := fderiv ℝ f u.1 u.2
def jet1 (x : ℝ → E) (t : ℝ) := (x t,deriv x t)
lemma chain {f : E → F} (hx : Sm x 0) (hf : Sm f (x 0)) :
    deriv (f ∘ x) =ᶠ[𝓝 0] tan f ∘ jet1 x := by
  filter_upwards [diff hx,hx.continuousAt.eventually (diff hf)] with t ht hu
  exact (hu.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv

lemma J.comp {f : E → F} (h : J n x y) (hx : Sm x 0) (hy : Sm y 0)
    (hf : Sm f (x 0)) : J n (f ∘ x) (f ∘ y) := by
  induction n generalizing E with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    simp [this,h.val]
  | succ n ih =>
    apply J.make (congrArg f h.val)
    refine (J.germ (chain hx hf)).trans (J.trans ?_ (J.germ (chain hy (h.val ▸ hf : Sm f (y 0))).symm))
    exact ih (h.down.pair h.next hx hy (der hx) (der hy))
      (hx.prodMk (der hx)) (hy.prodMk (der hy))
      (((hf.fderiv_right (m := ∞) (by simp)).comp (f := @Prod.fst E E) (jet1 x 0) contDiffAt_fst).clm_apply contDiffAt_snd)

end
end W
end

/-! ## Path -/
section
open Filter Topology Set NormedSpace
open scoped ContDiff
namespace W
noncomputable section
abbrev I := ↥(Icc (0:ℝ) 1)
def clamp (t : ℝ) : I := projIcc 0 1 zero_le_one t
def last : I := ⟨1,by simp⟩
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
abbrev Path (A : Type) [TopologicalSpace A] := C(I,A)
def ext (f : Path A) (t : ℝ) := f (clamp t)
omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma ext_cont (f : Path A) : Continuous (ext f) :=
  f.continuous.comp (continuous_projIcc (h := zero_le_one))
omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma ext_val (f : Path A) (t : I) : ext f t = f t := by
  simp only [ext,clamp,projIcc_of_mem zero_le_one t.property]
omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma intg (f : Path A) (a b : ℝ) : IntervalIntegrable (ext f) MeasureTheory.volume a b :=
  (ext_cont f).intervalIntegrable _ _

def prim : Path A →L[ℝ] Path A := by
  let L : Path A →ₗ[ℝ] Path A :=
    { toFun := fun f => ⟨fun t => ∫ x in (0:ℝ)..(t:ℝ), ext f x,
        (intervalIntegral.continuous_primitive (intg f) 0).comp continuous_subtype_val⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_add (intg f _ _) (intg g _ _)
      map_smul' := by
        intro c f
        apply ContinuousMap.ext
        intro t
        exact intervalIntegral.integral_smul c (ext f) }
  apply L.mkContinuous 1
  intro f
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := ext f) (a := 0) (b := t) (C := ‖f‖)
      (fun x _ => f.norm_coe_le_norm (clamp x))).trans ?_
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

def op (r : Path A) : Path A →L[ℝ] Path A :=
  1 - prim.comp ((ContinuousLinearMap.mul ℝ (Path A)).flip r)

def evolve (r : Path A) : Path A := Ring.inverse (op r) 1
def good (r : Path A) := IsUnit (op r) ∧ IsUnit (evolve r)
omit [CompleteSpace A] in
@[simp] lemma op_zero : op (0 : Path A) = 1 := by simp [op]; exact sub_zero (1 : Path A →L[ℝ] Path A)
omit [CompleteSpace A] in
@[simp] lemma evolve_zero : evolve (0 : Path A) = 1 := by simp [evolve]
omit [CompleteSpace A] in
lemma op_sm : Sm (op (A := A)) 0 := by
  let M := (ContinuousLinearMap.compL ℝ (Path A) (Path A) (Path A)) prim
  let K : Path A →L[ℝ] (Path A →L[ℝ] Path A) := M.comp (ContinuousLinearMap.mul ℝ (Path A)).flip
  have hk : Sm K 0 := by exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path A) (F := Path A →L[ℝ] Path A) (n := ∞) K).contDiffAt (x := (0 : Path A))
  exact (contDiffAt_const (c := (1 : Path A →L[ℝ] Path A))).sub hk

lemma inv_sm {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    Sm (@Ring.inverse R _) 1 := contDiffAt_ringInverse ℝ (1 : Rˣ)

lemma evolve_sm : Sm (evolve (A := A)) 0 := by
  have sm : Sm Ring.inverse (op (0 : Path A)) := by rw [op_zero]; exact inv_sm (R := Path A →L[ℝ] Path A)
  exact (sm.comp 0 op_sm).clm_apply contDiffAt_const

lemma good_near : ∀ᶠ r : Path A in 𝓝 0, good r := by
  have h : ∀ᶠ r : Path A in 𝓝 0, IsUnit (op r) :=
    (op_sm (A := A)).continuousAt.eventually ((Units.isOpen (R := Path A →L[ℝ] Path A)).eventually_mem (show IsUnit (op (0 : Path A)) by rw [op_zero];exact isUnit_one))
  have k : ∀ᶠ r : Path A in 𝓝 0, IsUnit (evolve r) :=
    (evolve_sm (A := A)).continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (evolve (0 : Path A)) by rw [evolve_zero];exact isUnit_one))
  exact h.and k

omit [CompleteSpace A] in
lemma equation (r g : Path A) : op r g = g - prim (g*r) := rfl
omit [CompleteSpace A] in
lemma solve {r : Path A} (hr : good r) : op r (evolve r) = 1 :=
  congrArg (fun L : Path A →L[ℝ] Path A => L 1) (Ring.mul_inverse_cancel _ hr.1)
omit [CompleteSpace A] in
lemma unique {r g : Path A} (hr : good r) (hg : op r g = 1) : evolve r = g := by
  unfold evolve
  rw [← hg]
  exact congrArg (fun L : Path A →L[ℝ] Path A => L g) (Ring.inverse_mul_cancel _ hr.1)
omit [CompleteSpace A] in
lemma prim_val (f : Path A) (t : I) : prim f t = ∫ x in (0:ℝ)..(t:ℝ), ext f x := rfl

omit [CompleteSpace A] in
lemma ext_eq {r : Path A} (hr : good r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ext (evolve r) t = 1 + ∫ x in (0:ℝ)..t, ext (evolve r * r) x := by
  have h := solve hr
  rw [equation,sub_eq_iff_eq_add] at h
  conv => lhs; rw [h]
  simp only [ext,clamp,projIcc_of_mem zero_le_one ht,ContinuousMap.add_apply,
    ContinuousMap.one_apply,prim_val]

omit [CompleteSpace A] in
lemma ext_start {r : Path A} (hr : good r) : ext (evolve r) 0 = 1 := by
  simp [ext_eq hr (show (0:ℝ) ∈ Icc 0 1 by simp)]

lemma ext_der {r : Path A} (hr : good r) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ext (evolve r)) (ext (evolve r) t * ext r t) t := by
  have j := intervalIntegral.integral_hasDerivAt_right (intg (evolve r * r) 0 t)
    ((ext_cont _).stronglyMeasurableAtFilter _ _) (ext_cont _).continuousAt
  apply (j.const_add 1).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact ext_eq hr hu
end
end W
end

/-! ## Transport -/
section
open Filter Topology Set NormedSpace
open scoped ContDiff
namespace W
noncomputable section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
def constant : A →L[ℝ] Path A := by
  let L : A →ₗ[ℝ] Path A :=
    { toFun := ContinuousMap.const I
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 fun x => by
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun _ => le_rfl

def lift (r : Path A) (z : A) := Ring.inverse (evolve r) * constant z * evolve r
def endpoint (a : A) (r : Path A) := evolve r last * a
@[simp] lemma start (a : A) : endpoint a 0 = a := by unfold endpoint; rw [evolve_zero, ContinuousMap.one_apply,one_mul]

lemma carry_add (r : Path A) (u v : ℝ) (x y : A) :
    lift r (u • x + v • y) = u • lift r x + v • lift r y := by
  simp only [lift,map_add,map_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]

lemma transport {r : Path A} (hr : good r) (z : A) :
    evolve r * lift r z = constant z * evolve r := by
  rw [lift,← mul_assoc,← mul_assoc,Ring.mul_inverse_cancel _ hr.2,one_mul]

variable [CompleteSpace A]
lemma endpoint_sm (a : A) : Sm (endpoint a) 0 :=
  ((ContinuousMap.evalCLM ℝ last (M := A)).contDiff.contDiffAt.comp 0
    (evolve_sm (A := A))).mul contDiffAt_const

lemma field_sm {a : A} {F : A → A} (hf : Sm F a) :
    Sm (fun r => lift r (F (endpoint a r))) 0 := by
  have sm : Sm Ring.inverse (evolve (0 : Path A)) := by rw [evolve_zero]; exact inv_sm
  have h : Sm F (endpoint a 0) := by simpa
  have k : Sm (constant ∘ F ∘ endpoint a) 0 :=
    (constant (A := A)).contDiff.contDiffAt.comp 0 (h.comp 0 (endpoint_sm a))
  exact ((sm.comp 0 evolve_sm).mul k).mul evolve_sm

def twist (r : Path A) (w : A) : Path A :=
  ⟨fun t => exp ((t:ℝ) • w) * evolve r t,
    ((show Continuous (exp : A → A) from continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt).comp (continuous_subtype_val.smul continuous_const)).mul
      (evolve r).continuous⟩
lemma twist_val (r : Path A) (w : A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ext (twist r w) t = exp (t • w) * ext (evolve r) t := by
  unfold ext clamp
  rw [projIcc_of_mem zero_le_one ht]
  rfl

lemma twist_der {r : Path A} (hr : good r) (v : ℝ) (z : A) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ext (twist r (v • z))) (ext (twist r (v • z) * (r + v • lift r z)) t) t := by
  have hh := (hasDerivAt_exp_smul_const (v • z) t).mul (ext_der hr ht)
  have he : ext (twist r (v • z) * (r + v • lift r z)) t =
      exp (t • v • z) * (v • z) * ext (evolve r) t +
      exp (t • v • z) * (ext (evolve r) t * ext r t) := by
    have hc : ext (evolve r) t * ext (lift r z) t = z * ext (evolve r) t :=
      DFunLike.congr_fun (transport hr z) (clamp t)
    change ext (twist r (v • z)) t * (ext r t + v • ext (lift r z) t) = _
    rw [twist_val r _ (Ioo_subset_Icc_self ht),mul_assoc,mul_add,mul_smul_comm,hc,
      mul_add,add_comm, mul_assoc _ (v • z),smul_mul_assoc]
  rw [he]
  apply hh.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact twist_val r _ hu

theorem path_shift {r : Path A} (hr : good r) (v : ℝ) (z : A)
    (hn : good (r + v • lift r z)) :
    evolve (r + v • lift r z) = twist r (v • z) := by
  apply unique hn
  rw [equation]
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.sub_apply,ContinuousMap.one_apply,prim_val]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (ext_cont (twist r (v • z))).continuousOn
    (fun u hu => twist_der hr v z (t := u) ⟨hu.1,hu.2.trans_le t.property.2⟩)
    (intg _ _ _)
  rw [e,ext_val,twist_val _ _ (show (0:ℝ) ∈ Icc 0 1 by simp),ext_start hr]
  simp

theorem project {r : Path A} (hr : good r) (a : A) (v : ℝ) (z : A)
    (hn : good (r + v • lift r z)) :
    endpoint a (r + v • lift r z) = exp (v • z) * endpoint a r := by
  unfold endpoint
  rw [path_shift hr v z hn]
  change exp ((1:ℝ) • v • z) * evolve r last * a = _
  rw [one_smul,mul_assoc]

theorem fixed {r : Path A} (hr : good r) (v : ℝ) (z : A)
    (hn : good (r + v • lift r z)) :
    lift (r + v • lift r z) z = lift r z := by
  apply hn.2.mul_right_inj.mp
  rw [transport hn,path_shift hr v z hn]
  apply ContinuousMap.ext
  intro t
  have hc : evolve r t * lift r z t = z * evolve r t :=
    DFunLike.congr_fun (transport hr z) t
  have h := (((Commute.refl z).smul_right v).smul_right (t:ℝ)).exp_right
  change z * (exp ((t:ℝ) • v • z) * evolve r t) =
    exp ((t:ℝ) • v • z) * evolve r t * lift r z t
  rw [mul_assoc _ (evolve r t),hc,← mul_assoc,h.eq,mul_assoc]
end
end W
end

/-! ## Transfer -/
section
open Filter Topology Set
open scoped ContDiff
namespace W
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y : ℝ → E} {p s : ℕ} {f : E → E}
def Sol (f : E → E) (x : ℝ → E) := ∀ᶠ t in 𝓝 0, HasDerivAt x (f (x t)) t

lemma sol_sm (hx : Sol f x) (hf : Sm f (x 0)) : Sm x 0 := by
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    apply contDiffAt_zero.mpr
    exact ⟨_,hx,fun t ht => (HasDerivAt.continuousAt ht).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,⟨_,hx,fun _ ht => HasDerivAt.hasFDerivAt ht⟩,
      (contDiffAt_const (c := (1 : ℝ →L[ℝ] ℝ))).smulRight
        ((contDiffAt_infty.mp hf n).comp 0 ih)⟩

lemma solution [CompleteSpace E] {a : E} (hf : Sm f a) :
    ∃ x, x 0 = a ∧ Sol f x := by
  obtain ⟨x,hx,ε,hε,h⟩ := ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (hf.of_le (by simp)) 0
  exact ⟨x,hx, (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith : 0-ε< (0:ℝ))
    (by linarith : 0 < 0+ε))).mono h⟩

lemma solder (hx : Sol f x) : deriv x =ᶠ[𝓝 0] f ∘ x :=
  hx.mono fun _ ht => ht.deriv

lemma solutionJet (hx : Sol f x) (hy : Sol f y) (hf : Sm f (x 0)) (e : x 0 = y 0) :
    J p x y := by
  induction p with
  | zero => intro i hi; simp [show i = 0 by omega,e]
  | succ n ih =>
    exact J.make e ((J.germ (solder hx)).trans ((ih.comp (sol_sm hx hf)
      (sol_sm hy (e ▸ hf)) hf).trans (J.germ (solder hy).symm)))

variable (U V : ℕ → ℝ)
def rk (f : E → E) (a : E) (t : ℝ) : ℕ → E × E
  | 0 => (a,0)
  | i+1 =>
    let S := rk f a t i
    let d := U i • S.2 + t • f S.1
    (S.1 + V i • d,d)

def pos (f : E → E) (a : E) (i : ℕ) (t : ℝ) := (rk U V f a t i).1
def vel (f : E → E) (a : E) (i : ℕ) (t : ℝ) := (rk U V f a t i).2

@[simp] lemma zero_rk (f : E → E) (a : E) (i : ℕ) :
    rk U V f a 0 i = (a,0) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rk,ih]
@[simp] lemma zero_pos (f : E → E) (a : E) (i : ℕ) :
    pos U V f a i 0 = a := by simp [pos]

lemma smooth_rk {a : E} (hf : Sm f a) (i : ℕ) :
    Sm (pos U V f a i) 0 ∧ Sm (vel U V f a i) 0 := by
  induction i with
  | zero => exact ⟨contDiffAt_const,contDiffAt_const⟩
  | succ i ih =>
    have h : Sm f (pos U V f a i 0) := by simpa
    have d := (ih.2.const_smul (U i)).add (contDiffAt_id.smul (h.comp 0 ih.1))
    exact ⟨ih.1.add (d.const_smul (V i)), d⟩

def ClassicalOrder (s p : ℕ) : Prop :=
  ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (g : T → T) (z : ℝ → T), Sm g (z 0) → Sol g z → J p (pos U V g (z 0) s) z

variable {U V}
lemma J.add {a b : ℝ → E} (h : J p x y) (k : J p a b)
    (hx : Sm x 0) (hy : Sm y 0) (ha : Sm a 0) (hb : Sm b 0) :
    J p (fun t => x t + a t) (fun t => y t + b t) :=
  (h.pair k hx hy ha hb).comp (hx.prodMk ha) (hy.prodMk hb)
    (f := fun z : E × E => z.1 + z.2) (contDiffAt_fst.add contDiffAt_snd)

lemma J.cs (h : J p x y) (hx : Sm x 0) (hy : Sm y 0) (c : ℝ) :
    J p (fun t => c • x t) (fun t => c • y t) :=
  h.comp hx hy (f := fun v => c • v) (contDiffAt_id.const_smul c)
lemma J.ts (h : J p x y) (hx : Sm x 0) (hy : Sm y 0) :
    J p (fun t => t • x t) (fun t => t • y t) :=
  (J.pair (x := id) (y := id) (fun _ _ => rfl) h contDiffAt_id contDiffAt_id hx hy).comp
    (contDiffAt_id.prodMk hx) (contDiffAt_id.prodMk hy)
    (f := fun z : ℝ × E => z.1 • z.2) (contDiffAt_fst.smul contDiffAt_snd)

lemma J.lift (h : J p x y) (hx : Sm x 0) (hy : Sm y 0) (L : E →L[ℝ] F) :
    J p (L ∘ x) (L ∘ y) := h.comp hx hy L.contDiff.contDiffAt

lemma restrictedStep (U V : ℕ → ℝ) (P : E →L[ℝ] F) (B : F →L[ℝ] E)
    {a : E} (hf : Sm f a) (ha : B (P a) = a)
    (fix : ∀ i ≤ s, J p (pos U V f a i) (B ∘ P ∘ pos U V f a i)) :
    let g := P ∘ f ∘ B
    J p (P ∘ pos U V f a s) (pos U V g (P a) s) ∧
    J p (P ∘ vel U V f a s) (vel U V g (P a) s) := by
  let g := P ∘ f ∘ B
  have hg : Sm g (P a) := P.contDiff.contDiffAt.comp _ <|
    (show Sm f (B (P a)) by rwa [ha]).comp _ B.contDiff.contDiffAt
  induction s with
  | zero =>
    exact ⟨fun _ _ => rfl,J.germ (.of_forall fun _ => map_zero P)⟩
  | succ i ih =>
    obtain ⟨hr,hd⟩ := ih (fun j hj => fix j (by omega))
    let r := pos U V f a i
    let d := vel U V f a i
    let R := pos U V g (P a) i
    let D := vel U V g (P a) i
    have ⟨sr,sd⟩ := smooth_rk U V hf i
    have ⟨sR,sD⟩ := smooth_rk U V hg i
    have sp : Sm (P ∘ r) 0 := P.contDiff.contDiffAt.comp _ sr
    have sb : Sm (B ∘ R) 0 := B.contDiff.contDiffAt.comp _ sR
    have fr : Sm f (r 0) := by simpa [r]
    have fb : Sm f (B (R 0)) := by simpa [R,ha]
    have hh := ((fix i (by omega)).trans (hr.lift sp sR B)).comp sr sb fr
    have j : J p (P ∘ f ∘ r) (g ∘ R) :=
      hh.lift (fr.comp _ sr) (fb.comp (f := B ∘ R) 0 sb) P
    have a1 : Sm (P ∘ d) 0 := P.contDiff.contDiffAt.comp _ sd
    have a2 : Sm (P ∘ f ∘ r) 0 := P.contDiff.contDiffAt.comp _ (fr.comp 0 sr)
    have a3 : Sm (g ∘ R) 0 := (show Sm g (R 0) by simpa [R]).comp 0 sR
    have j2 := (hd.cs a1 sD (U i)).add (j.ts a2 a3) (a1.const_smul _) (sD.const_smul _)
      (contDiffAt_id.smul a2) (contDiffAt_id.smul a3)
    have jd : J p (P ∘ vel U V f a (i+1)) (vel U V g (P a) (i+1)) := by
      refine J.trans (J.germ (.of_forall ?_)) j2
      intro t
      simp only [Function.comp_apply,vel,rk,map_add,map_smul]
      rfl
    refine ⟨?_,jd⟩
    have u : Sm (P ∘ vel U V f a (i+1)) 0 :=
      P.contDiff.contDiffAt.comp _ (smooth_rk U V hf _).2
    have w := (smooth_rk U V hg (i+1)).2
    refine J.trans (J.germ (.of_forall ?_)) (hr.add (jd.cs u w (V i)) sp sR
        (u.const_smul _) (w.const_smul _))
    intro t
    simp only [Function.comp_apply,pos,vel,rk,map_add,map_smul]

lemma restrictSolution (P : E →L[ℝ] F) (B : F →L[ℝ] E) (hf : Sm f (x 0))
    (hx : Sol f x) {z : ℝ → F} (hz : Sol (P ∘ f ∘ B) z) (hz0 : z 0 = P (x 0))
    (fix : J p x (B ∘ P ∘ x)) : J p (P ∘ x) z := by
  have sx := sol_sm hx hf
  have e : B (z 0) = x 0 := by rw [hz0]; exact fix.val.symm
  have fb : Sm f (B (z 0)) := by rwa [e]
  have sg : Sm (P ∘ f ∘ B) (z 0) :=
    P.contDiff.contDiffAt.comp _ (fb.comp (f := B) _ B.contDiff.contDiffAt)
  have sz := sol_sm hz sg
  induction p with
  | zero => intro i hi; simp [show i = 0 by omega,hz0]
  | succ n ih =>
    have hp : deriv (P ∘ x) =ᶠ[𝓝 0] P ∘ f ∘ x :=
      hx.mono fun t ht => (P.hasFDerivAt.comp_hasDerivAt t ht).deriv
    have j := fix.down.trans ((ih fix.down).lift (P.contDiff.contDiffAt.comp _ sx) sz B)
    have sb : Sm (B ∘ z) 0 := B.contDiff.contDiffAt.comp _ sz
    exact J.make hz0.symm <| (J.germ hp).trans <|
      ((j.comp sx sb hf).lift (hf.comp 0 sx) (fb.comp (f := B ∘ z) _ sb) P).trans
        (J.germ (solder hz).symm)

theorem finiteReduction (ord : ClassicalOrder U V s p) (hf : Sm f (x 0))
    (hx : Sol f x) : J p (pos U V f (x 0) s) x := by
  let curves : Option (Fin (s+1)) → ℝ → E
    | none => x
    | some i => pos U V f (x 0) i
  let coeff (z : Option (Fin (s+1)) × Fin (p+1)) := iteratedDeriv z.2 (curves z.1) 0
  let H := Submodule.span ℝ (range coeff)
  letI : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (finite_range coeff)
  let B := H.subtypeL
  obtain ⟨P,hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional H
  have fix (k : Option (Fin (s+1))) : J p (curves k) (B ∘ P ∘ curves k) := by
    have sk : Sm (curves k) 0 := by
      cases k with
      | none => exact sol_sm hx hf
      | some i => exact (smooth_rk U V hf i).1
    intro i hi
    have m : iteratedDeriv i (curves k) 0 ∈ H :=
      Submodule.subset_span ⟨(k,⟨i,by omega⟩),rfl⟩
    rw [linearJet B (P.contDiff.contDiffAt.comp _ sk),linearJet P sk]
    exact (congrArg B (hP ⟨_,m⟩)).symm
  have h0 : B (P (x 0)) = x 0 := (fix none).val.symm
  have hg : Sm (P ∘ f ∘ B) (P (x 0)) := P.contDiff.contDiffAt.comp _ <|
    (show Sm f (B (P (x 0))) by rwa [h0]).comp _ B.contDiff.contDiffAt
  obtain ⟨z,hz0,hz⟩ := solution hg
  have hr := restrictedStep (s := s) (p := p) U V P B hf h0
    (fun i hi => fix (some ⟨i,by omega⟩))
  have hs := ord H (P ∘ f ∘ B) z (by rwa [hz0]) hz
  rw [hz0] at hs
  have j := hr.1.trans (hs.trans (restrictSolution P B hf hx hz hz0 (fix none)).symm)
  exact (fix (some ⟨s,by omega⟩)).trans ((j.lift
    (P.contDiff.contDiffAt.comp _ (smooth_rk U V hf s).1)
    (P.contDiff.contDiffAt.comp _ (sol_sm hx hf)) B).trans (fix none).symm)
end
end W
end

/-! ## Bound -/
section
open Filter Topology Set
open scoped ContDiff
namespace W
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x y : ℝ → E} {p : ℕ}

def LocalOrder (p : ℕ) (x y : ℝ → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 b, ‖x t - y t‖ ≤ C * t^(p+1)

lemma smoothInterval (hx : Sm x 0) :
    ∃ b : ℝ, 0 < b ∧ ContDiffOn ℝ (p+1) x (Icc 0 b) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((contDiffAt_infty.mp hx (p+1)).eventually (by simp))
  simp only [Nat.cast_add, Nat.cast_one] at h
  refine ⟨r/2, by linarith, fun t ht => (h ?_).contDiffWithinAt⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

theorem bound (hx : Sm x 0) (hy : Sm y 0) (h : J p x y) : LocalOrder p x y := by
  obtain ⟨b,hb,hf⟩ := smoothInterval (p := p) (hx.sub hy)
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound hb.le hf
  refine ⟨|C|,abs_nonneg _,b,hb,fun t ht => ?_⟩
  have he : taylorWithinEval (fun u => x u - y u) p (Icc 0 b) 0 t = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have q := (contDiffAt_infty.mp (hx.sub hy) k)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hb) q (left_mem_Icc.mpr hb.le),
      ← iteratedDeriv_eq_iteratedFDeriv]
    change _ • iteratedDeriv k (x - y) 0 = 0
    rw [iteratedDeriv_sub (contDiffAt_infty.mp hx k)
        (contDiffAt_infty.mp hy k), h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
      sub_self,smul_zero]
  have z := hC t ht
  rw [he,sub_zero,sub_zero] at z
  exact z.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht.1 _))
end
end W
end

/-! ## Main -/
section
open Filter Topology Set NormedSpace
open scoped ContDiff
namespace W
noncomputable section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {F : A → A} {a : A} {U V : ℕ → ℝ} {s p : ℕ}

def expRK (U V : ℕ → ℝ) (F : A → A) (a : A) (h : ℝ) : ℕ → A × A
  | 0 => (a,0)
  | i+1 =>
    let S := expRK U V F a h i
    let d := U i • S.2 + h • F S.1
    (exp (V i • d) * S.1,d)

def field (F : A → A) (a : A) (r : Path A) := lift r (F (endpoint a r))
def output (U V : ℕ → ℝ) (F : A → A) (a : A) (s : ℕ) (h : ℝ) :=
  (expRK U V F a h s).1

lemma stageGood (hf : Sm F a) (U V : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ), good (pos U V (field F a) 0 i h) := by
  have sm := (smooth_rk U V (field_sm hf) i).1.continuousAt
  exact sm.eventually (by rw [zero_pos]; exact good_near)

theorem stages (hf : Sm F a) (U V : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ),
    endpoint a (pos U V (field F a) 0 i h) = (expRK U V F a h i).1 ∧
    vel U V (field F a) 0 i h = lift (pos U V (field F a) 0 i h) (expRK U V F a h i).2 := by
  induction i with
  | zero =>
    exact .of_forall fun _ => ⟨start a,by change (0 : Path A) = lift 0 0; simp [lift]⟩
  | succ i ih =>
    filter_upwards [ih, stageGood hf U V i,stageGood hf U V (i+1)] with h hi hg hn
    let r := pos U V (field F a) 0 i h
    let d := vel U V (field F a) 0 i h
    let Y := (expRK U V F a h i).1
    let D := (expRK U V F a h i).2
    let z := U i • D + h • F Y
    have eq1 : endpoint a r = Y := hi.1
    have eq2 : d = lift r D := hi.2
    have dd : vel U V (field F a) 0 (i+1) h = lift r z := by
      change U i • d + h • lift r (F (endpoint a r)) = _
      rw [eq2,eq1]
      exact (carry_add r _ _ _ _).symm
    have dr : pos U V (field F a) 0 (i+1) h = r + V i • lift r z :=
      congrArg (fun w => r + V i • w) dd
    rw [dr] at hn ⊢
    rw [dd]
    change endpoint a (r + V i • lift r z) = exp (V i • z) * Y ∧ lift r z = lift (r + V i • lift r z) z
    exact ⟨(project hg a (V i) z hn).trans (congrArg (fun w => exp (V i • z) * w) eq1),
      (fixed hg (V i) z hn).symm⟩

lemma direction (a : A) : ∀ᶠ r : Path A in 𝓝 0, ∀ z : A,
    fderiv ℝ (endpoint a) r (lift r z) = z * endpoint a r := by
  filter_upwards [diff (endpoint_sm a),eventually_eventually_nhds.mpr
    (good_near (A := A))] with r hd hg
  intro z
  let L (t : ℝ) := r + t • lift r z
  have h0 : L 0 = r := by exact (congrArg (fun w => r + w) (zero_smul ℝ (lift r z))).trans (add_zero r)
  have hl : HasDerivAt L (lift r z) 0 := by
    simpa [L] using (((hasDerivAt_id' (0:ℝ)).smul_const (lift r z)).const_add r)
  have he : endpoint a ∘ L =ᶠ[𝓝 0] fun t => exp (t • z) * endpoint a r := by
    have q : ∀ᶠ t in 𝓝 (0:ℝ), good (L t) := hl.continuousAt.eventually (by rwa [h0])
    exact q.mono fun t ht => project hg.self_of_nhds a t z ht
  have hd' : HasFDerivAt (endpoint a) (fderiv ℝ (endpoint a) r) (L 0) := by
    rw [h0]; exact hd.hasFDerivAt
  have hx := (hd'.comp_hasDerivAt 0 hl).congr_of_eventuallyEq he.symm
  simpa using hx.unique ((hasDerivAt_exp_smul_const z (0:ℝ)).mul_const (endpoint a r))

lemma exactProjection {x : ℝ → Path A} (hx : Sol (field F a) x) (h0 : x 0 = 0) :
    Sol (fun y => F y * y) (endpoint a ∘ x) := by
  have hc : Tendsto x (𝓝 0) (𝓝 0) := h0 ▸ (hx.self_of_nhds.continuousAt : ContinuousAt x 0)
  filter_upwards [hx,hc.eventually (diff (endpoint_sm a)),hc.eventually (direction a)] with t ht hd hd'
  have e := hd.hasFDerivAt.comp_hasDerivAt t ht
  unfold field at e
  rw [hd'] at e
  exact e

theorem orderJet (ord : ClassicalOrder U V s p) (hf : Sm F a)
    {y : ℝ → A} (hy : Sol (fun b => F b * b) y) (hy0 : y 0 = a) :
    J p (output U V F a s) y := by
  have hs : Sm (field F a) 0 := field_sm hf
  obtain ⟨x,h0,hx⟩ := solution hs
  have hs' : Sm (field F a) (x 0) := h0.symm ▸ hs
  have j := finiteReduction ord hs' hx
  rw [h0] at j
  have e : endpoint a ∘ pos U V (field F a) 0 s =ᶠ[𝓝 0] output U V F a s :=
    (stages hf U V s).mono fun _ ht => ht.1
  have he := exactProjection hx h0
  have b : (endpoint a ∘ x) 0 = a := by simp [h0]
  have g : Sm (fun z => F z * z) a := hf.mul contDiffAt_id
  have t := (smooth_rk U V hs s).1
  have u : Sm (endpoint a) (pos U V (field F a) 0 s 0) := by rw [zero_pos]; exact endpoint_sm a
  exact (J.germ e.symm).trans <| (j.comp t (sol_sm hx hs') u).trans <|
    solutionJet he hy (by rwa [b]) (b.trans hy0.symm)

/-- Finite-dimensional classical jet order implies local error of degree p+1
for the actual exponential update, in any real unital Banach algebra. -/
theorem orderTransfer (ord : ClassicalOrder U V s p) (hf : Sm F a)
    {y : ℝ → A} (hy : Sol (fun b => F b * b) y) (hy0 : y 0 = a) :
    LocalOrder p (output U V F a s) y := by
  have g : Sm (fun z => F z * z) a := hf.mul contDiffAt_id
  have t := (smooth_rk U V (field_sm hf) s).1
  have u : Sm (endpoint a) (pos U V (field F a) 0 s 0) := by rw [zero_pos]; exact endpoint_sm a
  have e : endpoint a ∘ pos U V (field F a) 0 s =ᶠ[𝓝 0] output U V F a s :=
    (stages hf U V s).mono fun _ ht => ht.1
  exact bound ((u.comp 0 t).congr_of_eventuallyEq e.symm) (sol_sm hy (by rwa [hy0]))
    (orderJet ord hf hy hy0)
end
end W
end

/-! ## Uniform -/
section
open Set Filter Topology NormedSpace Metric
open scoped ContDiff
namespace W
noncomputable section
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma dtime {g : E → ℝ → B} (h : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun w : E × ℝ => deriv (g w.1) w.2) := by
  have hh : ContDiff ℝ ∞ (fun w : E × ℝ => fderiv ℝ (g w.1) w.2) := by
    apply ContDiff.fderiv (m := ∞) (f := fun w : E × ℝ => g w.1) _ contDiff_snd (by simp)
    exact h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hh.clm_apply (contDiff_const (c := (1:ℝ)))

lemma iter_time {g : E → ℝ → B} (h : ContDiff ℝ ∞ (Function.uncurry g)) (n : ℕ) :
    ContDiff ℝ ∞ (fun w : E × ℝ => iteratedDeriv n (g w.1) w.2) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]; exact h
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact dtime (g := fun w => iteratedDeriv n (g w)) ih

lemma uniform {g : ℝ → ℝ → E} {T : ℝ} {p : ℕ} (h : ContDiff ℝ ∞ (Function.uncurry g))
    (j : ∀ t ∈ Icc 0 T, J p (g t) (fun _ => 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ b ∈ Icc (0:ℝ) 1, ‖g t b‖ ≤ C * b^(p+1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((iter_time h (p+1)).continuous.continuousOn (s := Icc 0 T ×ˢ Icc (0:ℝ) 1))
  refine ⟨|C| / p.factorial, by positivity, fun t ht b hb => ?_⟩
  have hg : ContDiff ℝ ∞ (g t) := h.comp (contDiff_const.prodMk contDiff_id)
  have he (k : ℕ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k (g t) (Icc 0 1) u = iteratedDeriv k (g t) u := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
        (contDiffAt_infty.mp hg.contDiffAt k) hu]
    rfl
  have z : taylorWithinEval (g t) p (Icc 0 1) 0 b = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have iz : iteratedDeriv k (fun _ : ℝ => (0:E)) 0 = 0 := by
      clear hk
      induction k with
      | zero => simp
      | succ k ih => simpa [iteratedDeriv_succ'] using ih
    rw [he k _ (by simp),j t ht k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),iz,smul_zero]
  have bnd : ∀ u ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (p+1) (g t) (Icc 0 1) u‖ ≤ |C| := by
    intro u hu
    rw [he _ _ hu]
    exact (hC (t,u) ⟨ht,hu⟩).trans (le_abs_self _)
  have allD : ContDiff ℝ ((p:WithTop ℕ∞)+1) (g t) := by
    rw [← Nat.cast_succ]; exact contDiff_infty.mp hg (p+1)
  have h1 := taylor_mean_remainder_bound zero_le_one
    allD.contDiffOn
    hb bnd
  rw [z,sub_zero,sub_zero,mul_div_right_comm] at h1
  exact h1

lemma stability [FiniteDimensional ℝ E] {G : ℝ → E → E}
    (hs : ContDiff ℝ ∞ (Function.uncurry G)) (h0 : G 0 = id) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ x ∈ closedBall (0:E) R,
    ∀ y ∈ closedBall (0:E) R, ‖G h y - G h x‖ ≤ (1+L*h)*‖y-x‖ := by
  let D (x : E) (h : ℝ) := fderiv ℝ (G h) x
  have ds : ContDiff ℝ ∞ (Function.uncurry D) := by
    have hh : ContDiff ℝ ∞ (fun w : ℝ × E => fderiv ℝ (G w.1) w.2) := by
      apply ContDiff.fderiv (m := ∞) (f := fun w : ℝ × E => G w.1) _ contDiff_snd (by simp)
      exact hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact hh.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨L,hL⟩ := ((isCompact_closedBall (0:E) R).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (dtime ds).continuous.continuousOn
  refine ⟨|L|,abs_nonneg _,fun h hh x hx y hy => ?_⟩
  have sm : ContDiff ℝ ∞ (G h) := hs.comp (contDiff_const.prodMk contDiff_id)
  refine (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z _ => sm.differentiable (by simp) z) ?_ hx hy
  intro z hz
  have s : ContDiff ℝ ∞ (D z) := ds.comp (contDiff_const.prodMk contDiff_id)
  have b := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := D z) (fun t _ => s.differentiable (by simp) t)
    (fun t ht => (hL (z,t) ⟨hz,ht⟩).trans (le_abs_self _))
    (left_mem_Icc.mpr zero_le_one) hh
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hh.1] at b
  have idn : ‖D z 0‖ ≤ 1 := by
    unfold D
    rw [h0,fderiv_id]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
  change ‖D z h‖ ≤ _
  calc
    _ ≤ ‖D z h - D z 0‖ + ‖D z 0‖ := by simpa using norm_add_le (D z h - D z 0) (D z 0)
    _ ≤ _ := by linarith
end
end W
end

/-! ## Global -/
section
open Set Filter Topology NormedSpace Metric
open scoped ContDiff
namespace W
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {p s : ℕ}

def GlobalOrder (p : ℕ) (T : ℝ) (G : ℝ → E → E) (y : ℝ → E) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Icc 0 δ, ∀ n : ℕ, n*h ≤ T →
    ‖(G h)^[n] (y 0) - y (n*h)‖ ≤ K * h^p

lemma scale {L C t h : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (1+L*h)*(t*C*Real.exp (L*t)*h^p) + C*h^(p+1) ≤
    (t+h)*C*Real.exp (L*(t+h))*h^p := by
  have he : 1 + L*h ≤ Real.exp (L*h) := by rw [add_comm]; exact Real.add_one_le_exp _
  have ge : 1 ≤ Real.exp (L*(t+h)) := Real.one_le_exp_iff.mpr (by positivity)
  have he1 := mul_le_mul_of_nonneg_right he
    (show 0 ≤ t*C*Real.exp (L*t)*h^p by positivity)
  have he2 := mul_le_mul_of_nonneg_left ge (show 0 ≤ C*h^(p+1) by positivity)
  calc
    _ ≤ _ := add_le_add he1 ((mul_one _).symm.le.trans he2)
    _ = _ := by rw [mul_add L,Real.exp_add,pow_succ]; ring

lemma accumulate [FiniteDimensional ℝ E] {G : ℝ → E → E} {y : ℝ → E}
    (hp : 0 < p) (ht : 0 ≤ T) (hg : ContDiff ℝ ∞ (Function.uncurry G))
    (h0 : G 0 = id) (hy : Continuous y)
    (loc : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ b ∈ Icc (0:ℝ) 1,
      ‖G b (y t) - y (t+b)‖ ≤ C * b^(p+1)) :
    GlobalOrder p T G y := by
  obtain ⟨C,hc,hC⟩ := loc
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hy.continuousOn
  obtain ⟨L,hl,hL⟩ := stability hg h0 (B+1)
  let K := T*C*Real.exp (L*T)
  have hk : 0 ≤ K := by unfold K; positivity
  have hδ : 0 < (K+1)⁻¹ := by positivity
  refine ⟨K,hk,min 1 (K+1)⁻¹,lt_min zero_lt_one hδ,fun h hh n hn => ?_⟩
  have hnn := hh.1
  have hu : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have small : K*h^p ≤ 1 := by
    calc
      _ ≤ (K+1)*h^1 := mul_le_mul (by linarith) (pow_le_pow_of_le_one hnn hu hp) (by positivity) (by positivity)
      _ ≤ (K+1)*(K+1)⁻¹ := by rw [pow_one]; exact mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _)) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have major (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ T) : t*C*Real.exp (L*t)*h^p ≤ K*h^p :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2 hc)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hl)) (Real.exp_pos _).le
        (mul_nonneg ht hc)) (by positivity)
  suffices ‖(G h)^[n] (y 0) - y (n*h)‖ ≤ (n*h)*C*Real.exp (L*(n*h))*h^p from
    this.trans (major _ (by positivity) hn)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    let t := (n:ℝ)*h
    have ht0 : 0 ≤ t := by unfold t; positivity
    have ht1 : t ≤ T := by unfold t; linarith
    have tI : t ∈ Icc 0 T := ⟨ht0,ht1⟩
    have hi := ih ht1
    let x := (G h)^[n] (y 0)
    have hxy : ‖x - y t‖ ≤ 1 := hi.trans ((major t ht0 ht1).trans small)
    have xb : x ∈ closedBall (0:E) (B+1) := by
      rw [mem_closedBall,dist_zero_right]
      have h := norm_add_le (x - y t) (y t)
      rw [sub_add_cancel] at h
      linarith [hB t tI]
    have yb : y t ∈ closedBall (0:E) (B+1) := by
      rw [mem_closedBall,dist_zero_right]; linarith [hB t tI]
    have hb := hL h ⟨hnn,hu⟩ (y t) yb x xb
    rw [Function.iterate_succ_apply']
    have tri := dist_triangle (G h x) (G h (y t)) (y (t+h))
    simp only [dist_eq_norm] at tri
    exact tri.trans <|
      (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
        (hC t tI h ⟨hnn,hu⟩)).trans (scale hl hc ht0 hnn)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {F : A → A} {U V : ℕ → ℝ} {y : ℝ → A}

def step (U V : ℕ → ℝ) (s : ℕ) (F : A → A) (h : ℝ) (a : A) := output U V F a s h
omit [CompleteSpace A] in
lemma step_zero : step U V s F 0 = id := by
  funext a
  have hh : expRK U V F a 0 s = (a,0) := by
    induction s with
    | zero => rfl
    | succ i ih => simp [expRK,ih]
  exact congrArg Prod.fst hh

lemma step_sm (hf : ContDiff ℝ ∞ F) (U V : ℕ → ℝ) (s : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (step U V s F)) := by
  have h : ContDiff ℝ ∞ (fun w : ℝ × A => expRK U V F w.2 w.1 s) := by
    induction s with
    | zero => exact contDiff_snd.prodMk contDiff_const
    | succ i ih =>
      have se : ContDiff ℝ ∞ (exp : A → A) := AnalyticOnNhd.contDiff fun x _ => exp_analytic x
      have sd := (ih.snd.const_smul (U i)).add (contDiff_fst.smul (hf.comp ih.fst))
      exact ((se.comp (sd.const_smul (V i))).mul ih.fst).prodMk sd
  exact h.fst

/-- Fixed-h global order on each finite time interval. The curve only
needs to satisfy the equation in a neighborhood of the segment. -/
theorem globalTransfer [FiniteDimensional ℝ A] (ord : ClassicalOrder U V s p)
    (hp : 0 < p) (ht : 0 ≤ T) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ y)
    (sol : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, HasDerivAt y (F (y u) * y u) u) :
    GlobalOrder p T (step U V s F) y := by
  have hs := step_sm hf U V s
  apply accumulate hp ht hs step_zero hy.continuous
  let g (t h : ℝ) := step U V s F h (y t) - y (t+h)
  have gs : ContDiff ℝ ∞ (Function.uncurry g) :=
    (hs.comp (contDiff_snd.prodMk (hy.comp contDiff_fst))).sub
      (hy.comp (contDiff_fst.add contDiff_snd))
  apply uniform gs
  intro t ht
  let z (u : ℝ) := y (t+u)
  have ez : z 0 = y t := by simp [z]
  have hz : Sol (fun w => F w * w) z := by
    have hc : Tendsto (fun u => t+u) (𝓝 (0:ℝ)) (𝓝 t) := by
      simpa [Pi.add_def, id] using ((continuous_const (y := t)).add continuous_id).tendsto (0:ℝ)
    filter_upwards [hc.eventually (sol t ht)] with u hu
    simpa [z,Function.comp_def] using hu.scomp u ((hasDerivAt_id' u).const_add t)
  have jo := orderJet ord hf.contDiffAt hz ez
  have so : Sm (output U V F (y t) s) 0 :=
    hs.contDiffAt.comp (f := fun h => (h,y t)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have sz : Sm z 0 := (hy.comp (contDiff_const.add contDiff_id)).contDiffAt
  have j := jo.add (b := -z) (a := -z) (fun _ _ => rfl) so sz sz.neg sz.neg
  have h1 : g t = fun u => output U V F (y t) s u + (-z) u := by
    funext u; exact sub_eq_add_neg _ _
  have h2 : (fun u => z u + (-z) u) = (fun _ => 0) := by funext u; simp
  rw [h2] at j
  rw [h1]
  exact j
end
end W
end

/-! ## Accuracy -/
section
open Set Filter Topology
open scoped ContDiff
namespace W
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p s : ℕ} {x y : ℝ → E} {U V : ℕ → ℝ}

lemma vanish {w d b : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (h : ∀ t ∈ Ioc 0 b, w ≤ d*t) : w ≤ 0 := by
  by_contra! h0
  let t := min b (w/(d+1))
  have ht : 0 < t := lt_min hb (by positivity)
  have he := h t ⟨ht,min_le_left _ _⟩
  have ht' : t * (d+1) ≤ w := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith

lemma zeroCoeff {f : ℝ → E} (hf : Sm f 0) {b C : ℝ} (hb : 0 < b) (hc : 0 ≤ C)
    (he : ∀ t ∈ Icc 0 b, ‖f t‖ ≤ C * t^(p+1)) (k : ℕ) (hk : k ≤ p) :
    iteratedDeriv k f 0 = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨a,ha,hs⟩ := smoothInterval (p := k) hf
    obtain ⟨D,hD⟩ := exists_taylor_mean_remainder_bound ha.le hs
    have form (t : ℝ) :
        taylorWithinEval f k (Icc 0 a) 0 t =
          ((k.factorial:ℝ)⁻¹ * t^k) • iteratedDeriv k f 0 := by
      rw [taylor_within_apply,Finset.sum_eq_single k]
      · rw [sub_zero,iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc ha)
            (contDiffAt_infty.mp hf k) (left_mem_Icc.mpr ha.le)]
        rfl
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc ha)
            (contDiffAt_infty.mp hf i) (left_mem_Icc.mpr ha.le),
          ← iteratedDeriv_eq_iteratedFDeriv, ih i (by omega) (by omega), smul_zero]
      · simp
    have hw : (k.factorial:ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ ≤ 0 := by
      apply vanish (lt_min (lt_min ha hb) zero_lt_one) (show 0 ≤ C+|D| by positivity)
      intro t ht
      have h0 := ht.1
      obtain ⟨ht',ht1⟩ := le_min_iff.mp ht.2
      obtain ⟨hta,htb⟩ := le_min_iff.mp ht'
      have hf1 := (he t ⟨h0.le,htb⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le ht1 (Nat.succ_le_succ hk)) hc)
      have hd := hD t ⟨h0.le,hta⟩
      rw [form,sub_zero] at hd
      let z := ((k.factorial:ℝ)⁻¹ * t^k) • iteratedDeriv k f 0
      have h2 : ‖z‖ ≤ (C+|D|)*t^(k+1) := by
        have hdi : ‖f t - z‖ ≤ |D| * t^(k+1) :=
          hd.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
        have tri := norm_sub_le (f t) (f t - z)
        rw [sub_sub_cancel] at tri
        rw [add_mul]
        exact tri.trans (add_le_add hf1 hdi)
      unfold z at h2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_succ] at h2
      apply le_of_mul_le_mul_right _ (show 0 < t^k by positivity)
      linarith only [h2]
    by_contra hne
    exact (not_lt_of_ge hw) (mul_pos (by positivity) (norm_pos_iff.mpr hne))

theorem jet_iff (hx : Sm x 0) (hy : Sm y 0) : LocalOrder p x y ↔ J p x y := by
  refine ⟨?_,bound hx hy⟩
  rintro ⟨C,hc,b,hb,h⟩ k hk
  have hh := zeroCoeff (f := x-y) (p := p) (hx.sub hy) hb hc h k hk
  rw [iteratedDeriv_sub (contDiffAt_infty.mp hx k) (contDiffAt_infty.mp hy k)] at hh
  exact sub_eq_zero.mp hh

def Ordinary (U V : ℕ → ℝ) (s p : ℕ) : Prop :=
  ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (g : T → T) (z : ℝ → T), Sm g (z 0) → Sol g z → LocalOrder p (pos U V g (z 0) s) z

theorem ordinary_iff : Ordinary U V s p ↔ ClassicalOrder U V s p := by
  constructor
  · intro h T _ _ _ g z hg hz
    exact (jet_iff (smooth_rk U V hg s).1 (sol_sm hz hg)).mp (h T g z hg hz)
  · intro h T _ _ _ g z hg hz
    exact (jet_iff (smooth_rk U V hg s).1 (sol_sm hz hg)).mpr (h T g z hg hz)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {F : A → A} {a : A} {w : ℝ → A} {T : ℝ}
theorem local_order (ord : Ordinary U V s p) (hf : Sm F a)
    (hy : Sol (fun b => F b * b) w) (hy0 : w 0 = a) :
    LocalOrder p (output U V F a s) w :=
  orderTransfer (ordinary_iff.mp ord) hf hy hy0

theorem global_order [FiniteDimensional ℝ A] (ord : Ordinary U V s p)
    (hp : 0 < p) (ht : 0 ≤ T) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ w)
    (sol : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, HasDerivAt w (F (w u) * w u) u) :
    GlobalOrder p T (step U V s F) w :=
  globalTransfer (ordinary_iff.mp ord) hp ht hf hy sol
end
end W
end

/-! ## Action -/
section
open Filter Topology Set NormedSpace
open scoped ContDiff
namespace W
noncomputable section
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

def orbit (a : E) : A →L[ℝ] E where
  toFun := fun b => b • a
  map_add' := fun b c => add_smul b c a
  map_smul' := fun b c => smul_assoc b c a
  cont := continuous_id.smul continuous_const

omit [CompleteSpace A] in
lemma actEq (F : E → A) (a : E) (U V : ℕ → ℝ) (s : ℕ) (h : ℝ) :
    let S := expRK U V (F ∘ orbit a) 1 h s
    actRK U V F a h s = (S.1 • a,S.2) := by
  induction s with
  | zero => simp [actRK,expRK]
  | succ i ih =>
    simp only [actRK,ih,expRK,Function.comp_apply,mul_smul]
    rfl

def actionMap : A →L[ℝ] E →L[ℝ] E :=
  ((Algebra.lsmul ℝ ℝ E).toLinearMap : A →ₗ[ℝ] E →ₗ[ℝ] E).mkContinuous₂ 1 fun c x => by
    rw [one_mul]; exact norm_smul_le c x

omit [CompleteSpace A] in
lemma fieldAction (hf : Sm F a) : Sm (fun b => F b • b) a := by
  exact (((actionMap (A := A) (E := E)).contDiff.contDiffAt.comp a hf).clm_apply contDiffAt_id)

theorem actionJet (ord : Ordinary U V s p) (hf : Sm F a)
    (hy : Sol (fun b => F b • b) y) (hy0 : y 0 = a) :
    J p (fun h => act U V s F h a) y := by
  let L : A →L[ℝ] E := orbit a
  have e : L 1 = a := one_smul A a
  have h : Sm (F ∘ L) 1 :=
    (show Sm F (L 1) by rwa [e]).comp _ L.contDiff.contDiffAt
  have g : Sm (fun z => F (L z) * z) 1 := h.mul contDiffAt_id
  obtain ⟨x,h0,hx⟩ := solution g
  have j := orderJet (ordinary_iff.mp ord) h hx h0
  have sx := sol_sm hx (by rwa [h0])
  have sol : Sol (fun b => F b • b) (L ∘ x) := by
    filter_upwards [hx] with t ht
    have d := L.hasFDerivAt.comp_hasDerivAt t ht
    change HasDerivAt (L ∘ x) ((F (L (x t)) * x t) • a) t at d
    rw [mul_smul] at d
    exact d
  have b : (L ∘ x) 0 = a := by rw [Function.comp_apply,h0,e]
  have k := solutionJet (p := p) sol hy (by rw [b]; exact fieldAction hf) (b.trans hy0.symm)
  have he : (fun t => act U V s F t a) = L ∘ output U V (F ∘ L) 1 s := by
    funext t
    exact congrArg Prod.fst (actEq F a U V s t)
  have t := (smooth_rk U V (field_sm h) s).1
  have u : Sm (endpoint 1) (pos U V (field (F ∘ L) 1) 0 s 0) := by rw [zero_pos]; exact endpoint_sm 1
  have heq : endpoint 1 ∘ pos U V (field (F ∘ L) 1) 0 s =ᶠ[𝓝 0] output U V (F ∘ L) 1 s :=
    (stages h U V s).mono fun _ ht => ht.1
  have so := (u.comp 0 t).congr_of_eventuallyEq heq.symm
  rw [he]
  exact (j.lift so sx L).trans k

lemma act_sm (hf : ContDiff ℝ ∞ F) (U V : ℕ → ℝ) (s : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (act U V s F)) := by
  have h : ContDiff ℝ ∞ (fun w : ℝ × E => actRK U V F w.2 w.1 s) := by
    induction s with
    | zero => exact contDiff_snd.prodMk contDiff_const
    | succ i ih =>
      have se : ContDiff ℝ ∞ (exp : A → A) := AnalyticOnNhd.contDiff fun x _ => exp_analytic x
      have sd := (ih.snd.const_smul (U i)).add (contDiff_fst.smul (hf.comp ih.fst))
      exact (((actionMap (A := A) (E := E)).contDiff.comp (se.comp (sd.const_smul (V i)))).clm_apply ih.fst).prodMk sd
  exact h.fst

theorem action_global [FiniteDimensional ℝ E] (ord : Ordinary U V s p)
    (hp : 0 < p) (ht : 0 ≤ T) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ y)
    (sol : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, HasDerivAt y (F (y u) • y u) u) :
    GlobalOrder p T (act U V s F) y := by
  have hs := act_sm hf U V s
  have z0 : act U V s F 0 = id := by
    funext b
    change (actRK U V F b 0 s).1 = b
    rw [actEq]
    exact (congrArg (fun z : A => z • b) (congrFun (step_zero (U := U) (V := V)
      (s := s) (F := F ∘ orbit b)) 1)).trans (one_smul A b)
  apply accumulate hp ht hs z0 hy.continuous
  let g (t h : ℝ) := act U V s F h (y t) - y (t+h)
  have gs : ContDiff ℝ ∞ (Function.uncurry g) :=
    (hs.comp (contDiff_snd.prodMk (hy.comp contDiff_fst))).sub
      (hy.comp (contDiff_fst.add contDiff_snd))
  apply uniform gs
  intro t ht
  let z (u : ℝ) := y (t+u)
  have ez : z 0 = y t := by simp [z]
  have hz : Sol (fun w => F w • w) z := by
    have hc : Tendsto (fun u => t+u) (𝓝 (0:ℝ)) (𝓝 t) := by
      simpa [Pi.add_def, id] using ((continuous_const (y := t)).add continuous_id).tendsto (0:ℝ)
    filter_upwards [hc.eventually (sol t ht)] with u hu
    simpa [z,Function.comp_def] using hu.scomp u ((hasDerivAt_id' u).const_add t)
  have jo := actionJet ord hf.contDiffAt hz ez
  have so : Sm ((fun h => act U V s F h (y t))) 0 :=
    hs.contDiffAt.comp (f := fun h => (h,y t)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have sz : Sm z 0 := (hy.comp (contDiff_const.add contDiff_id)).contDiffAt
  have j := jo.add (b := -z) (a := -z) (fun _ _ => rfl) so sz sz.neg sz.neg
  have h1 : g t = fun u => (fun h => act U V s F h (y t)) u + (-z) u := by
    funext u; exact sub_eq_add_neg _ _
  have h2 : (fun u => z u + (-z) u) = (fun _ => 0) := by funext u; simp
  rw [h2] at j
  rw [h1]
  exact j
end
end W
end

/-! ## Checks -/
section
open Filter Topology
open scoped ContDiff
namespace W
noncomputable section

/-- A positive test of the actual finite-dimensional premise. -/
theorem euler : Ordinary (fun _ => 0) (fun _ => 1) 1 1 := by
  apply ordinary_iff.mpr
  intro E _ _ _ f x _ hx
  apply J.make (zero_pos _ _ _ _ _)
  intro k hk
  have he : pos (fun _ => 0) (fun _ => 1) f (x 0) 1 = fun t => x 0 + t • f (x 0) := by
    funext t
    simp [pos,rk]
  rw [he,show k = 0 by omega,iteratedDeriv_zero,iteratedDeriv_zero]
  have d := (((hasDerivAt_id' (0:ℝ)).smul_const (f (x 0))).const_add (x 0)).deriv
  simpa using d.trans (by simpa using hx.self_of_nhds.deriv.symm :
    (1:ℝ) • f (x 0) = deriv x 0)

/-- The same coefficients cannot satisfy the premise at order two. -/
theorem euler_fails : ¬ Ordinary (fun _ => 0) (fun _ => 1) 1 2 := by
  intro h
  have sol : Sol (id : ℝ → ℝ) Real.exp := .of_forall fun t => Real.hasDerivAt_exp t
  have j := ordinary_iff.mp h ℝ id Real.exp contDiffAt_id sol 2 le_rfl
  have ee : pos (fun _ => 0) (fun _ => 1) id (Real.exp 0) 1 = fun t : ℝ => 1 + t := by
    funext t
    simp [pos,rk]
  have d : deriv (fun t : ℝ => 1+t) = fun _ => 1 := by
    funext t
    exact ((hasDerivAt_id' t).const_add 1).deriv
  rw [ee] at j
  have de : deriv Real.exp = Real.exp := by funext t; exact (Real.hasDerivAt_exp t).deriv
  rw [iteratedDeriv_succ' (n := 1) (f := Real.exp),de,iteratedDeriv_one (f := Real.exp),de,Real.exp_zero] at j
  rw [iteratedDeriv_succ' (n := 1),d,iteratedDeriv_one] at j
  simp at j
end
end W
end

/-! ## Basis -/
section
namespace Residual

theorem kernel_aaabb (aaabb aabab aabba abaab ababa abbaa baaab baaba babaa bbaaa : ℝ)
    (swap_aabab : aabab + (-1) * aabba = 0)
    (swap_abaab : abaab + (-1) * ababa = 0)
    (swap_baaab : baaab + (-1) * baaba = 0)
    (sh_a_aabb : (3) * aaabb + aabab + aabba = 0)
    (sh_aa_abb : (3) * aaabb + (2) * aabab + (2) * aabba + abaab + ababa + abbaa = 0)
    (sh_a_abab : (2) * aabab + (2) * abaab + ababa = 0)
    (sh_aa_bab : aabab + (2) * abaab + ababa + (3) * baaab + (2) * baaba + babaa = 0)
    (sh_aa_bba : aabba + ababa + (2) * abbaa + baaba + (2) * babaa + (3) * bbaaa = 0)
    (sh_a_baab : abaab + (3) * baaab + baaba = 0)
    (sh_ab_aab : abaab + (3) * aabab + (6) * aaabb = 0)
    : aaabb = 0 ∧ aabab = 0 ∧ aabba = 0 ∧ abaab = 0 ∧ ababa = 0 ∧ abbaa = 0 ∧ baaab = 0 ∧ baaba = 0 ∧ babaa = 0 ∧ bbaaa = 0 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · linear_combination (-7/15) * sh_a_aabb + (-7/15) * swap_aabab + (-2/15) * swap_abaab + (-2/15) * sh_a_abab + (2/5) * sh_ab_aab
  · linear_combination (6/5) * swap_aabab + (6/5) * sh_a_aabb + (1/5) * swap_abaab + (1/5) * sh_a_abab + (-3/5) * sh_ab_aab
  · linear_combination (6/5) * sh_a_aabb + (1/5) * swap_aabab + (1/5) * swap_abaab + (1/5) * sh_a_abab + (-3/5) * sh_ab_aab
  · linear_combination (1/5) * swap_abaab + (1/5) * sh_a_abab + (-4/5) * swap_aabab + (-4/5) * sh_a_aabb + (2/5) * sh_ab_aab
  · linear_combination (1/5) * sh_a_abab + (-4/5) * swap_aabab + (-4/5) * sh_a_aabb + (-4/5) * swap_abaab + (2/5) * sh_ab_aab
  · linear_combination (1/5) * swap_aabab + sh_aa_abb + (-9/5) * sh_a_aabb + (1/5) * swap_abaab + (-4/5) * sh_a_abab + (2/5) * sh_ab_aab
  · linear_combination (1/4) * swap_baaab + (1/5) * sh_a_aabb + (1/5) * swap_aabab + (-1/20) * sh_a_abab + (1/4) * sh_a_baab + (-1/20) * swap_abaab + (-1/10) * sh_ab_aab
  · linear_combination (1/5) * sh_a_aabb + (1/5) * swap_aabab + (-1/20) * sh_a_abab + (-3/4) * swap_baaab + (1/4) * sh_a_baab + (-1/20) * swap_abaab + (-1/10) * sh_ab_aab
  · linear_combination (-5/4) * sh_a_baab + (-11/20) * sh_a_abab + sh_aa_bab + (9/20) * swap_abaab + (3/4) * swap_baaab + (1/5) * sh_a_aabb + (1/5) * swap_aabab + (-1/10) * sh_ab_aab
  · linear_combination (-1/10) * sh_ab_aab + (13/15) * sh_a_aabb + (-2/15) * swap_aabab + (-13/60) * swap_abaab + (47/60) * sh_a_abab + (-2/3) * sh_aa_bab + (-1/4) * swap_baaab + (1/3) * sh_aa_bba + (-2/3) * sh_aa_abb + (3/4) * sh_a_baab

theorem kernel_aabc (aabc aacb abac abca acab acba baac baca bcaa caab caba cbaa : ℝ)
    (swap_aabc : aabc + (-1) * aacb = 0)
    (swap_abac : abac + (-1) * abca = 0)
    (swap_acab : acab + (-1) * acba = 0)
    (swap_baac : baac + (-1) * baca = 0)
    (swap_caab : caab + (-1) * caba = 0)
    (sh_a_abc : (2) * aabc + abac + abca = 0)
    (sh_aa_bc : aabc + abac + abca + baac + baca + bcaa = 0)
    (sh_a_acb : (2) * aacb + acab + acba = 0)
    (sh_aa_cb : aacb + acab + acba + caab + caba + cbaa = 0)
    (sh_a_bac : abac + (2) * baac + baca = 0)
    (sh_ab_ac : abac + (2) * aabc + (2) * aacb + acab = 0)
    (sh_ab_ca : abca + acba + acab + caba + (2) * caab = 0)
    : aabc = 0 ∧ aacb = 0 ∧ abac = 0 ∧ abca = 0 ∧ acab = 0 ∧ acba = 0 ∧ baac = 0 ∧ baca = 0 ∧ bcaa = 0 ∧ caab = 0 ∧ caba = 0 ∧ cbaa = 0 := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · linear_combination (1/2) * swap_aabc + (-1/4) * sh_a_abc + (-1/4) * swap_abac + (-1/4) * sh_a_acb + (1/2) * sh_ab_ac + (-1/4) * swap_acab
  · linear_combination (-1/4) * sh_a_abc + (-1/2) * swap_aabc + (-1/4) * swap_abac + (-1/4) * sh_a_acb + (1/2) * sh_ab_ac + (-1/4) * swap_acab
  · linear_combination (3/4) * swap_abac + (-1/2) * swap_aabc + (1/4) * sh_a_acb + (-1/2) * sh_ab_ac + (1/4) * swap_acab + (3/4) * sh_a_abc
  · linear_combination (-1/2) * swap_aabc + (1/4) * sh_a_acb + (-1/2) * sh_ab_ac + (1/4) * swap_acab + (-1/4) * swap_abac + (3/4) * sh_a_abc
  · linear_combination (3/4) * swap_acab + (3/4) * sh_a_acb + (1/4) * sh_a_abc + (1/2) * swap_aabc + (-1/2) * sh_ab_ac + (1/4) * swap_abac
  · linear_combination (3/4) * sh_a_acb + (1/4) * sh_a_abc + (1/2) * swap_aabc + (-1/4) * swap_acab + (-1/2) * sh_ab_ac + (1/4) * swap_abac
  · linear_combination (1/3) * swap_baac + (-1/4) * sh_a_abc + (1/6) * swap_aabc + (-1/12) * sh_a_acb + (1/6) * sh_ab_ac + (-1/4) * swap_abac + (-1/12) * swap_acab + (1/3) * sh_a_bac
  · linear_combination (-1/4) * sh_a_abc + (1/6) * swap_aabc + (-1/12) * sh_a_acb + (-2/3) * swap_baac + (1/6) * sh_ab_ac + (-1/4) * swap_abac + (-1/12) * swap_acab + (1/3) * sh_a_bac
  · linear_combination (-2/3) * sh_a_bac + (1/4) * swap_abac + sh_aa_bc + (-3/4) * sh_a_abc + (1/3) * swap_baac + (1/6) * swap_aabc + (-1/12) * sh_a_acb + (1/6) * sh_ab_ac + (-1/12) * swap_acab
  · linear_combination (1/3) * swap_caab + (1/2) * sh_ab_ac + (-1/6) * swap_aabc + (-5/12) * sh_a_abc + (-1/12) * swap_abac + (-1/4) * swap_acab + (-7/12) * sh_a_acb + (1/3) * sh_ab_ca
  · linear_combination (1/2) * sh_ab_ac + (-1/6) * swap_aabc + (-5/12) * sh_a_abc + (-1/12) * swap_abac + (-1/4) * swap_acab + (-7/12) * sh_a_acb + (-2/3) * swap_caab + (1/3) * sh_ab_ca
  · linear_combination (-2/3) * sh_ab_ca + (7/12) * sh_a_abc + (-1/12) * swap_abac + (-1/12) * sh_a_acb + (-1/6) * swap_aabc + sh_aa_cb + (1/3) * swap_caab + (-1/2) * sh_ab_ac + (1/4) * swap_acab

end Residual
end

/-! ## Williamson -/
section
/- A word is stored with its latest letter first. For example, y :: x :: v
   represents the chronological word reverse(v) x y. -/
namespace Williamson
noncomputable section
variable {L : Type}
abbrev Series (L : Type) := List L → ℝ
abbrev Row (L : Type) := L → ℝ

/-- At offset 0 this appends a straight segment to the path.
    Removing k letters from the head contributes the product of increments
    divided by 1*2*...*k. -/
def appendExp (T : Series L) (z : Row L) : ℕ → List L → ℝ
  | _, [] => T []
  | n, x::v => T (x::v) + z x * appendExp T z (n+1) v / ((n:ℝ)+1)

def inc (V : ℝ) (Z : Row L) : Row L := fun a => V * Z a

def skew (T : Series L) (Z : Row L) (x y : L) (v : List L) :=
  Z y * T (x::v) - Z x * T (y::v)

def gap (T : Series L) (x y : L) (v : List L) :=
  T (y::x::v) - T (x::y::v)

theorem slope_fixed (T : Series L) (Z : Row L) (V : ℝ) (x y : L) (v : List L) :
    skew (appendExp T (inc V Z) 0) Z x y v = skew T Z x y v := by
  simp only [skew, appendExp, inc]
  ring

theorem affine (T : Series L) (Z : Row L) (V : ℝ) (x y : L) (v : List L) :
    gap (appendExp T (inc V Z) 0) x y v = gap T x y v + V * skew T Z x y v := by
  simp only [gap, skew, appendExp, inc]
  ring

variable (U V : ℕ → ℝ) (X : ℕ → Row L)
def carry : ℕ → Row L
  | 0 => fun _ => 0
  | i+1 => fun a => U i * carry i a + X i a

def seriesAt : ℕ → Series L
  | 0 => fun w => if w.isEmpty then 1 else 0
  | i+1 => appendExp (seriesAt i) (inc (V i) (carry U X (i+1))) 0

def scalarAt (q : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | i+1 =>
    let r := scalarAt q i
    let d := U i * r.1 + q i
    (d, r.2 + V i * d)

/-- This is the predicted fresh input, with both shorter tensor values taken
    strictly before the stage that samples X. -/
def source (x y : L) (v : List L) (i : ℕ) :=
  skew (seriesAt U V X i) (X i) x y v

theorem swap (x y : L) (v : List L) (s : ℕ) :
    scalarAt U V (source U V X x y v) s =
      (skew (seriesAt U V X s) (carry U X s) x y v,
       gap (seriesAt U V X s) x y v) := by
  induction s with
  | zero => simp [scalarAt, skew, gap, seriesAt, carry]
  | succ i ih =>
    simp only [scalarAt, ih, seriesAt, slope_fixed, affine]
    simp only [source, skew, carry]
    apply Prod.ext <;> dsimp <;> ring

end
end Williamson

namespace Lift
noncomputable section
variable {E G H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
variable (U V : ℕ → ℝ) (h : ℝ) (F : G → H)
variable (move : G → ℝ → H → G) (g₀ : G)
variable (π : E → G) (A : E → H →ₗ[ℝ] E) (r₀ : E)

def grp : ℕ → G × H
  | 0 => (g₀,0)
  | i+1 =>
      let S := grp i
      let z := U i • S.2 + h • F S.1
      (move S.1 (V i) z,z)

def lin : ℕ → E × E
  | 0 => (r₀,0)
  | i+1 =>
      let S := lin i
      let z := U i • S.2 + h • (A S.1 (F (π S.1)))
      (S.1 + V i • z,z)

/-- Conditional algebraic transfer of the entire state for arbitrary stage
    lists. The two chart identities are explicit hypotheses. This does not
    formalize the existence, regularity or local order of a chart. -/
theorem stages
    (start : π r₀ = g₀)
    (project : ∀ (r : E) (v : ℝ) (z : H),
      π (r + v • A r z) = move (π r) v z)
    (fixed : ∀ (r : E) (v : ℝ) (z : H),
      A (r + v • A r z) z = A r z)
    (s : ℕ) :
    let S := lin U V h F π A r₀ s
    let T := grp U V h F move g₀ s
    π S.1 = T.1 ∧ S.2 = A S.1 T.2 := by
  induction s with
  | zero => simp [lin, grp, start]
  | succ i ih =>
      dsimp only at ih
      let S := lin U V h F π A r₀ i
      let T := grp U V h F move g₀ i
      have hh : U i • S.2 + h • A S.1 (F (π S.1)) =
          A S.1 (U i • T.2 + h • F T.1) := by
        rw [map_add, map_smul, map_smul, ← ih.2, ← ih.1]
      dsimp only [S, T] at hh
      simp only [lin, grp, hh, project, fixed]
      rw [ih.1]
      exact ⟨rfl,True.intro⟩
end
end Lift
end

#print axioms W.local_order

#print axioms W.global_order

#print axioms W.actionJet

#print axioms W.action_global
