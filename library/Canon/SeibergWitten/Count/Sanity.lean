/-
Tests for the perturbations of the Seiberg-Witten equations and the count of monopoles.
-/
import Canon.SeibergWitten.Count
import Canon.SeibergWitten.Gauge.Sanity
import Canon.SeibergWitten.Linearization.Sanity
import Canon.SeibergWitten.Monopole.Sanity
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.Lemmas.SeibergWitten.PillowWall
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsExact
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsFrames
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.TorusBaseCurvature
import Canon.Lemmas.SeibergWitten.TorusClosedForms
import Canon.Lemmas.SeibergWitten.TorusExactForms
import Canon.Lemmas.SeibergWitten.TorusGauge
import Canon.Lemmas.SeibergWitten.TorusGaugeFixing
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Tests for the perturbations and the count of monopoles

General facts, for every three-manifold with a frame:

* the closed two-forms of class `L²_k` contain `0` and are closed under sums and constant
  multiples, and decrease with `k`; they do not change when the frame is replaced by its
  combinations with the rows of an invertible constant matrix, a frame which is orthonormal for
  another metric;
* the restricted perturbations are closed two-forms, and a closed two-form is a restricted
  perturbation exactly when none of its monopoles is reducible (has a spinor vanishing almost
  everywhere);
* on a line of closed two-forms which contains a restricted perturbation at most one point is
  not a restricted perturbation: they are the complement of an affine subspace of the closed
  forms;
* for the spin-c structure of a field of the frame the base gauge field is flat, so `0` is
  neither a restricted nor a suitable perturbation;
* for a suitable perturbation no monopole is reducible;
* if there are no monopoles, the count is `0` and only `0`, and a perturbation is suitable
  exactly when it is restricted, for a smooth vector field without zeros;
* a perturbation is suitable, and an integer is a count of monopoles, only for a smooth vector
  field without zeros, the fields which define spin-c structures (the fields of a frame are
  such): for a field with a zero no perturbation is suitable and no integer is a count;
* for a positive smooth multiple `f u` of the vector field the restricted perturbations, the
  suitable perturbations and the counts of monopoles are those of `u`: the equations, the
  gauge action and the signs depend on the field through its direction only, as the spin-c
  structure of the field does;
* on every compact Hausdorff three-manifold without boundary, for every frame: a two-form with
  smooth components `c` in the frame is a closed two-form of class `L²_k` exactly when
  `∑ i, (e i (c i) + (div e i) * c i)`, the value of its exterior derivative on the frame,
  vanishes identically (the divergence theorem for the frame, in
  `Canon.Lemmas.Manifold.Divergence.Frame`);
* on every compact Hausdorff three-manifold without boundary the closed two-forms of class
  `L²_k` are the same for all smooth frames: the space depends neither on the frame nor on the
  metric for which the frame is orthonormal, nor on an orientation;
* on every compact Hausdorff three-manifold without boundary the restricted perturbations are
  the same for two smooth frames in which the direction of `u` has vanishing derivatives, for
  instance two frames with the common field `u`: both base gauge fields are flat, and the
  exterior derivative of a one-form of class `L²_1` does not depend on the frame.
* on every compact Hausdorff three-manifold without boundary the restricted perturbations are
  the same for two smooth frames `e` and `e' i = ∑ j, A i j • e j` with `A` a map into the
  rotation group, that is for two orthonormal frames of one metric and one orientation, and
  every smooth vector field `u` without zeros: the base gauge fields of the two frames differ
  by `i β` for a smooth one-form `β`, so the space `P_k (σ)` depends on the metric, the
  orientation and the vector field only;
* more generally, they are the same for two smooth frames `e` and `e' i = ∑ j, A i j • e j`
  with `A` a map into the matrices of positive determinant, that is for two frames of one
  orientation, orthonormal for any two metrics: the space `P_k (σ)` does not depend on the
  metric;
* on every compact Hausdorff three-manifold without boundary, for two smooth frames `e` and
  `e' i = ∑ j, A i j • e j` with `A` a map into the rotation group and every smooth vector field
  `u` without zeros, a perturbation is suitable for one frame exactly when it is suitable for
  the other, and an integer is the count of monopoles for one frame exactly when it is the
  count for the other: the rotation of configurations `(ψ, a) ↦ (rotQ A ψ, A (a - β))` is a
  bijection which respects monopoles, gauge equivalence, irreducibility, non-degeneracy and
  signs (`Canon.Lemmas.SeibergWitten.FrameRotation`), so the count is that of the metric, the
  orientation and the spin-c structure, not of the frame;
* on every compact Hausdorff three-manifold without boundary, for every frame and every vector
  field, the exterior derivative `dβ` of a one-form with smooth components is a closed two-form
  of every Sobolev class, and `η + dβ` is a restricted perturbation exactly when `η` is: as the
  condition on the class of `η` in the source, membership in `P_k (σ)` depends on `η` modulo
  exact forms only.

On the flat cube (`Manifold.cubeFrame`, the open cube of side `π` in the flat coordinates
`θ i = arctan (x i)`):

* a two-form with continuously differentiable components of class `L²_k` in the frame and
  vanishing divergence is closed; so are the forms with constant components;
* the form `θ⁰ • θ¹ ∧ θ²` is not closed;
* the constant form `t • θ¹ ∧ θ²` is the exterior derivative of a one-form of class `L²_1`, so
  it is not a restricted perturbation; neither is the closed form `arctan (x 2) • θ¹ ∧ θ²`,
  whose coefficient is the flat coordinate along the third field.

On flat space (`Manifold.stdFrame`, of infinite volume), for a form with constant components in
the frame, not all zero:

* the form is not a closed two-form of class `L²_k`, so it is not suitable;
* it has no monopoles of class `L²_1` at all, so its count of monopoles is `0` and only `0`.

On the flat three-torus (`Manifold.FlatTorus.torusFrame`, a closed three-manifold), for the
spin-c structure of a coordinate field:

* the forms with constant components in the coordinate frame are closed two-forms of every
  Sobolev class;
* the closed two-forms of class `L²_k` are described by Fourier series: the components `c i` of
  the form are square integrable with `|n|^(2k) |ĉ i n|²` summable, and `∑ i, n i * ĉ i n = 0`
  for every frequency `n`; for every `k` there is a form which is a closed two-form of class
  `L²_m` exactly for `m ≤ k`, so these spaces are all different;
* a form with constant components is a restricted perturbation exactly when it is not zero, so
  the restricted perturbation space is not empty;
* in general the form with components `c` is a restricted perturbation exactly when it is a
  closed two-form of class `L²_k` and the integral over the torus of one of its components, a
  period of the form, is not zero: the class `c(σ)` vanishes and the condition of the source on
  the de Rham class is seen, by Hodge theory in Fourier coefficients
  (`Canon.Lemmas.SeibergWitten.TorusExactForms`);
* the same for every two-form `η`, with the periods, the integrals of its values on the pairs
  `e (i + 1), e (i + 2)` of coordinate fields: the wall is the subspace of the closed forms with
  vanishing periods, of codimension three, the first Betti number of the torus;
* more generally, for every vector field `u` whose base gauge field has a closed curvature form
  `F_{A₀} = i F` of class `L²`, a two-form `η` is a restricted perturbation exactly when it is a
  closed two-form of class `L²_k` and `η + F` has a non-zero period: the class of `η` is not
  that of `-F`, which is `2 π c(σ)`;
* every smooth nowhere zero vector field `u` is such a field: the curvature form of its base
  gauge field, the pull-back of minus the area form of the sphere by the direction of `u`, is a
  closed two-form of every Sobolev class; so the description of the wall by the periods of
  `η + F` holds for every spin-c structure of the torus;
* for such a vector field `u` the restricted perturbations are open and dense in the closed
  two-forms of class `L²_k`, as in the source for `b₁ > 0`: a closed form of class `L²_k` whose
  components are close in the mean to those of a restricted perturbation is one, and every
  closed form of class `L²_k` becomes one after adding an arbitrarily small constant form;
* for the zero perturbation, which lies on the wall, no integer is a count of monopoles: the
  reducible monopoles with constant one-forms fall into infinitely many gauge equivalence
  classes;
* for the spin-c structure of the third coordinate field and the perturbation
  `(t² / 4) • θ⁰ ∧ θ¹`, `t ≠ 0`, every monopole of class `L²_1` is gauge equivalent to the
  constant spinor `t` with the base gauge field (Weitzenböck formula and gauge fixing, in
  `Canon.Lemmas.SeibergWitten.TorusGaugeFixing`): the moduli space is one point;
* this perturbation is suitable for `0 < |t| ≤ 1`, and for `t = 1` the count of monopoles is `1`
  and only `1`;
* for every perturbation two counts of monopoles are equal, and a suitable perturbation has
  exactly one count: gauge equivalence is an equivalence relation, and the sign and
  non-degeneracy are invariant under the gauge group.

Still on the flat three-torus, for the spin-c structure of the pillowcase field
`cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2` (`SeibergWitten.pillowField`), whose class
`c(σ)` is not zero (the Jacobian of its direction is nowhere negative and not identically zero,
in `Canon.Lemmas.SeibergWitten.PillowField`), and the curvature form `F = F_{A₀} / i` of its base
gauge field:

* the multiples `t F` are closed two-forms of every Sobolev class;
* `t F` is a restricted perturbation exactly when `t ≠ -1`, the class of `-F` being
  `2 π c(σ)`; so the zero form is a restricted perturbation, unlike for a field of the frame,
  and `F` itself is one, unlike `-F`;
* an arbitrary two-form is a restricted perturbation exactly when it is a closed two-form of
  class `L²_k` whose periods are not those of `-F`, namely `0`, `0` and the integral of the
  Jacobian of the direction, which is positive: the wall is an affine subspace of codimension
  three of the closed forms which does not pass through zero.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {k : ℕ}
  {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The zero form is a closed two-form of every Sobolev class. -/
theorem zero_mem_closedTwoForms (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ closedTwoForms he k := by
  refine ⟨fun i j => ?_, fun w _ _ => ?_⟩
  · exact memFrameL2Sobolev_zero he k
  · have h0 : (fun x => ∑ i : Fin 3, frameDeriv e i w x *
        (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x ![e (i + 1) x, e (i + 2) x]) =
        fun _ => 0 := by
      funext x
      exact Finset.sum_eq_zero fun i _ => mul_zero _
    rw [h0]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

/-- The sum of two closed two-forms of class `L²_k` is one. -/
theorem add_mem_closedTwoForms (h : η ∈ closedTwoForms he k) (h' : η' ∈ closedTwoForms he k) :
    η + η' ∈ closedTwoForms he k := by
  refine ⟨fun i j => (h.1 i j).add (h'.1 i j), fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 w hw hc
  obtain ⟨h1', h2'⟩ := h'.2 w hw hc
  have h0 : (fun x => ∑ i : Fin 3, frameDeriv e i w x *
      (η + η') x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      (∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x]) +
        ∑ i : Fin 3, frameDeriv e i w x * η' x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  rw [h0]
  exact ⟨h1.add h1', by rw [integral_add h1 h1', h2, h2', add_zero]⟩

/-- A constant multiple of a closed two-form of class `L²_k` is one. -/
theorem smul_mem_closedTwoForms (t : ℝ) (h : η ∈ closedTwoForms he k) :
    t • η ∈ closedTwoForms he k := by
  refine ⟨fun i j => (h.1 i j).const_smul t, fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 w hw hc
  have h0 : (fun x => ∑ i : Fin 3, frameDeriv e i w x *
      (t • η) x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      t * ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h0]
  exact ⟨h1.const_mul t, by rw [integral_const_mul, h2, mul_zero]⟩

/-- The closed two-forms of class `L²_{k+1}` are of class `L²_k`. -/
theorem closedTwoForms_succ_subset (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    closedTwoForms he (k + 1) ⊆ closedTwoForms he k :=
  fun _ h => ⟨fun i j => (h.1 i j).of_succ, h.2⟩

/-- **The closed two-forms of class `L²_k` do not depend on the metric**, among the metrics of
the frames with the fields `∑ j, A i j • e j`, for `A` an invertible constant matrix: such a
frame is orthonormal for another metric, and its closed two-forms of Sobolev class `L²_k` are
those of the frame `e`.  The components of a two-form in the two frames are combinations of one
another with constant coefficients, and the pairing `(d w ∧ η) (e 0, e 1, e 2)` with a test
function is multiplied by `det A` while the volume is divided by `|det A|`. -/
theorem closedTwoForms_matrix_smul (he : IsLocalFrameOn I E ∞ e univ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) (k : ℕ) :
    closedTwoForms (isLocalFrameOn_matrix_smul he hA) k = closedTwoForms he k := by
  refine Subset.antisymm ?_ (closedTwoForms_subset_matrix_smul he hA k)
  have hA' : IsUnit A⁻¹.det := (Matrix.isUnit_nonsing_inv_det_iff).2 hA
  have h2 := closedTwoForms_subset_matrix_smul (isLocalFrameOn_matrix_smul he hA) hA' k
  have heq : (fun i x => ∑ j, A⁻¹ i j • ∑ l, A j l • e l x) = e := by
    funext i x
    exact Manifold.sum_inv_smul_sum_smul e hA i x
  rwa [closedTwoForms_congr_frame heq _ he k] at h2

/-- **The closed two-forms of class `L²_k` do not depend on the frame.**  On a compact Hausdorff
three-manifold without boundary, as the closed manifolds of the source, the closed two-forms of
Sobolev class `L²_k` of any two smooth frames are the same.  So the space depends neither on the
frame nor on the metric for which the frame is orthonormal, and the two frames need not define
the same orientation: the components of a two-form in the second frame are combinations, with
smooth coefficients, of its components in the first, and the pairing
`(d w ∧ η) (e 0, e 1, e 2)` with a test function and the volume change by the determinant of the
matrix of one frame in the other and by the inverse of its absolute value. -/
theorem closedTwoForms_eq_of_frames_of_compactSpace [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) :
    closedTwoForms he k = closedTwoForms he' k :=
  closedTwoForms_eq_of_frames he he' k

/-- The restricted perturbations are closed two-forms. -/
theorem restrictedPerturbations_subset (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ) :
    restrictedPerturbations he u k ⊆ closedTwoForms he k :=
  fun _ h => h.1

/-- **The restricted perturbations are those without reducible monopoles.**  A closed two-form
`η` of class `L²_k` lies in the restricted perturbation space exactly when no monopole for `η`
has a spinor that vanishes almost everywhere. -/
theorem mem_restrictedPerturbations_iff_forall_isMonopole (hη : η ∈ closedTwoForms he k) :
    η ∈ restrictedPerturbations he u k ↔
      ∀ c : Configuration he, IsMonopole he u η c →
        ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 := by
  constructor
  · rintro ⟨-, h⟩ c hc h0
    refine h ⟨oneFormOfConfiguration he c, ?_⟩
    filter_upwards [hc, h0, oneFormOfConfiguration_ae he c] with x hx hx0 hxa i
    rw [hxa]
    have h2 := congrFun (congrArg Prod.snd hx) i
    simp only [seibergWittenAt, hx0] at h2
    have h3 : quadratic (direction he u x) 0 (Pi.single i 1) = 0 := by
      simp [quadratic, spinorInner, clifford]
      rfl
    rw [h3] at h2
    simp only [Complex.zero_im, mul_zero, zero_sub, Prod.snd_zero, Pi.zero_apply,
      neg_eq_zero] at h2
    exact h2
  · intro h
    refine ⟨hη, ?_⟩
    rintro ⟨a, ha⟩
    refine h (reducibleConfiguration he a) ?_ ?_
    · filter_upwards [ha, reducibleConfiguration_ae he a] with x hx hxa
      rw [hxa, seibergWittenAt_reducible]
      refine Prod.ext rfl ?_
      funext i
      simp only [hx i, neg_zero, Prod.snd_zero, Pi.zero_apply]
    · filter_upwards [reducibleConfiguration_ae he a] with x hxa
      rw [hxa]

/-- **The restricted perturbations are the complement of an affine subspace of the closed
forms.**  On a line `s ↦ η + s • η'` of closed two-forms which contains a restricted
perturbation, at most one point is not a restricted perturbation: if two points were excluded,
the gauge fields whose curvatures are minus these two forms would span a line of gauge fields
excluding every point.  So the restricted perturbations are open and dense along such a line. -/
theorem subsingleton_setOf_notMem_restrictedPerturbations (hη : η ∈ closedTwoForms he k)
    (hη' : η' ∈ closedTwoForms he k) {s₀ : ℝ}
    (h₀ : η + s₀ • η' ∈ restrictedPerturbations he u k) :
    {s : ℝ | η + s • η' ∉ restrictedPerturbations he u k}.Subsingleton := by
  intro s₁ hs₁ s₂ hs₂
  by_contra h12
  have hc : ∀ s : ℝ, η + s • η' ∈ closedTwoForms he k := fun s =>
    add_mem_closedTwoForms hη (smul_mem_closedTwoForms s hη')
  have ex : ∀ s : ℝ, η + s • η' ∉ restrictedPerturbations he u k →
      ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
        curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
          + (η + s • η') x ![e (i + 1) x, e (i + 2) x] = 0 := by
    intro s hs
    by_contra hne
    exact hs ⟨hc s, hne⟩
  obtain ⟨a₁, ha₁⟩ := ex s₁ hs₁
  obtain ⟨a₂, ha₂⟩ := ex s₂ hs₂
  have hd : s₂ - s₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  refine h₀.2 ⟨a₁ + ((s₀ - s₁) / (s₂ - s₁)) • (a₂ - a₁), ?_⟩
  have hco : ((a₁ + ((s₀ - s₁) / (s₂ - s₁)) • (a₂ - a₁) : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
      Lp ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2 (frameVolume e)) =
      a₁.1 + ((s₀ - s₁) / (s₂ - s₁)) • (a₂.1 - a₁.1) := rfl
  filter_upwards [ha₁, ha₂, Lp.coeFn_add a₁.1 (((s₀ - s₁) / (s₂ - s₁)) • (a₂.1 - a₁.1)),
    Lp.coeFn_smul ((s₀ - s₁) / (s₂ - s₁)) (a₂.1 - a₁.1), Lp.coeFn_sub a₂.1 a₁.1]
    with x hx₁ hx₂ hadd hsmul hsub i
  have hval : (a₁ + ((s₀ - s₁) / (s₂ - s₁)) • (a₂ - a₁) : ↥(frameSobolevJets (Fin 3 → ℝ) he)).1 x =
      a₁.1 x + ((s₀ - s₁) / (s₂ - s₁)) • (a₂.1 x - a₁.1 x) := by
    rw [hco, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply]
  rw [hval, curvature_add_smul_sub]
  have k₁ := hx₁ i
  have k₂ := hx₂ i
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at k₁ k₂ ⊢
  have hkey : (s₀ - s₁) / (s₂ - s₁) * (s₂ - s₁) = s₀ - s₁ := div_mul_cancel₀ _ hd
  linear_combination (1 - (s₀ - s₁) / (s₂ - s₁)) * k₁ + ((s₀ - s₁) / (s₂ - s₁)) * k₂ -
    (η' x ![e (i + 1) x, e (i + 2) x]) * hkey

/-- The zero form is not a restricted perturbation for the spin-c structure of a field of the
frame: the base gauge field is flat, so `(0, A₀)` is a reducible monopole and the class of
`0` is `2 π i c(σ) = 0`. -/
theorem zero_notMem_restrictedPerturbations_frame (he : IsLocalFrameOn I E ∞ e univ)
    (j : Fin 3) (k : ℕ) :
    (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∉ restrictedPerturbations he (e j) k := by
  rintro ⟨-, h⟩
  refine h ⟨0, ?_⟩
  filter_upwards [Lp.coeFn_zero ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2 (frameVolume e)]
    with x hx i
  have h1 : ((0 : ↥(frameSobolevJets (Fin 3 → ℝ) he)).1 x) = 0 := hx
  rw [h1, curvature_frame]
  simp

/-- **The restricted perturbations do not depend on the frame**, when both base gauge fields are
flat.  Let `e` and `e'` be two smooth frames of a compact Hausdorff three-manifold without
boundary, as the closed manifolds of the source, and let the direction of `u` have vanishing
derivatives along both frames.  Then the restricted perturbation spaces of the two frames are
the same set of two-forms: the closed two-forms of class `L²_k` are the same, and a gauge field
of class `L²_1` with `F_A + i η = 0` for one frame is one for the other, the components of its
one-form being changed by the matrix of one frame in the other, because the exterior derivative
of a one-form of class `L²_1` does not depend on the frame.  The two frames need not be
orthonormal for the same metric. -/
theorem restrictedPerturbations_eq_of_frames_of_frameDeriv_direction_eq_zero [T2Space M]
    [CompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hn : ∀ i x, frameDeriv e i (direction he u) x = 0)
    (hn' : ∀ i x, frameDeriv e' i (direction he' u) x = 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k :=
  restrictedPerturbations_eq_of_frames he he' hn hn' k

/-- For a common field of two smooth frames of a compact Hausdorff three-manifold without
boundary, the restricted perturbations of the two frames are the same: the condition on the
class of the perturbation does not depend on the other two fields of the frame, nor on the
metric. -/
theorem restrictedPerturbations_eq_of_frames_of_frame_field [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {j j' : Fin 3} (h : e' j' = e j) (k : ℕ) :
    restrictedPerturbations he (e j) k = restrictedPerturbations he' (e j) k := by
  refine restrictedPerturbations_eq_of_frames he he' (fun i x => ?_) (fun i x => ?_) k
  · rw [direction_frame_eq he j]
    exact frameDeriv_fun_const _ _ _ x
  · rw [← h, direction_frame_eq he' j']
    exact frameDeriv_fun_const _ _ _ x

/-- **The restricted perturbations depend on the metric and the orientation only.**  Let `e`
be a smooth frame of a compact Hausdorff three-manifold without boundary and let the fields
`e' i = ∑ j, A i j • e j`, for a map `A` into the rotation group `SO(3)`, form a smooth frame;
the orthonormal frames of the metric and of the orientation of `e` are of this form.  Then for
every smooth vector field `u` without zeros the restricted perturbation spaces `P_k (σ)` of the
two frames are the same: the directions of `u` in the two frames differ by the rotation `A`,
the pull-backs of the area form of the sphere differ by the exterior derivative of a smooth
one-form `β`, and the base gauge fields by `i β`. -/
theorem restrictedPerturbations_eq_of_frames_of_specialOrthogonalGroup [T2Space M]
    [CompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k :=
  restrictedPerturbations_eq_of_specialOrthogonalGroup he he' hA hAe hu hu0 k

/-- **The restricted perturbations do not depend on the metric.**  Let `e` be a smooth frame of
a compact Hausdorff three-manifold without boundary and let the fields
`e' i = ∑ j, A i j • e j`, for a map `A` into the matrices of positive determinant, form a
smooth frame; the frames of the orientation of `e`, orthonormal for any metric, are of this
form.  Then for every smooth vector field `u` without zeros the restricted perturbation spaces
`P_k (σ)` of the two frames are the same: as the condition on the class of the perturbation in
the source, the space depends on the orientation and the vector field only.  The pull-backs of
the area form of the sphere by the directions of `u` in the two frames differ by the exterior
derivative of a smooth one-form `β`, and the base gauge fields by `i β`. -/
theorem restrictedPerturbations_eq_of_frames_of_det_pos [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ x, 0 < (A x).det)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k :=
  restrictedPerturbations_eq_of_forall_det_pos he he' hA hAe hu hu0 k

/-- **The restricted perturbations depend on the de Rham class only.**  On a compact Hausdorff
three-manifold without boundary, for every frame and every vector field, let `β` be a one-form
with smooth components `β l = β (e l)` in the frame and `dβ` its exterior derivative, the
two-form with the components `(dβ) (e (i + 1), e (i + 2))` of `Manifold.frameCurl`.  Then `dβ`
is a closed two-form of every Sobolev class, and `η + dβ` is a restricted perturbation exactly
when `η` is: as the condition `[η] ≠ 2 π i c(σ)` of the source, membership in `P_k (σ)` depends
on `η` modulo exact forms only.  A gauge field `A` with `F_A + i (η + dβ) = 0` gives the gauge
field `A + i β` for `η`. -/
theorem add_frameTwoForm_frameCurl_mem_restrictedPerturbations_iff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    {β : Fin 3 → M → ℝ} (hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (β l))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    frameTwoForm he (fun x i => frameCurl he β i x) ∈ closedTwoForms he k ∧
      (η + frameTwoForm he (fun x i => frameCurl he β i x) ∈ restrictedPerturbations he u k ↔
        η ∈ restrictedPerturbations he u k) := by
  have hd := frameTwoForm_frameCurl_mem_closedTwoForms he k hβ
  refine ⟨hd, ?_⟩
  have hval : ∀ (x : M) (i : Fin 3),
      (η + frameTwoForm he (fun x i => frameCurl he β i x)) x ![e (i + 1) x, e (i + 2) x] =
        η x ![e (i + 1) x, e (i + 2) x] + frameCurl he β i x := by
    intro x i
    change η x ![e (i + 1) x, e (i + 2) x]
      + frameTwoForm he (fun x i => frameCurl he β i x) x ![e (i + 1) x, e (i + 2) x] = _
    rw [frameTwoForm_apply_succ]
  have hiff := exists_frameSobolevJets_curvature_add_frameCurl_iff he u hβ η
  simp only [← hval] at hiff
  constructor
  · rintro ⟨hcl, hno⟩
    refine ⟨?_, fun hex => hno (hiff.2 hex)⟩
    have h1 := add_mem_closedTwoForms hcl (smul_mem_closedTwoForms (-1) hd)
    have h2 : η + frameTwoForm he (fun x i => frameCurl he β i x)
        + (-1 : ℝ) • frameTwoForm he (fun x i => frameCurl he β i x) = η := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      change η x v + frameTwoForm he (fun x i => frameCurl he β i x) x v
        + (-1 : ℝ) * frameTwoForm he (fun x i => frameCurl he β i x) x v = η x v
      ring
    rwa [h2] at h1
  · rintro ⟨hcl, hno⟩
    exact ⟨add_mem_closedTwoForms hcl hd, fun hex => hno (hiff.1 hex)⟩

/-- A suitable perturbation is a restricted perturbation. -/
theorem IsSuitable.mem_restrictedPerturbations (h : IsSuitable he u k η) :
    η ∈ restrictedPerturbations he u k :=
  h.1

/-- The zero form is not a suitable perturbation for the spin-c structure of a field of the
frame. -/
theorem not_isSuitable_zero_frame (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (k : ℕ) :
    ¬ IsSuitable he (e j) k (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  fun h => zero_notMem_restrictedPerturbations_frame he j k h.1

/-- For a suitable perturbation no monopole is reducible: the spinor of a monopole does not
vanish almost everywhere. -/
theorem IsSuitable.not_ae_eq_zero (h : IsSuitable he u k η) {c : Configuration he}
    (hc : IsMonopole he u η c) : ¬ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 :=
  (mem_restrictedPerturbations_iff_forall_isMonopole h.1.1).1 h.1 c hc

/-- **The monopoles of a suitable perturbation are non-degenerate**: a triple `(φ, b, f)` of class
`L²_1` which the linearised operator of such a monopole sends to zero is zero. -/
theorem IsSuitable.eq_zero_of_linearization_eq_zero (h : IsSuitable he u k η)
    {c : Configuration he} (hc : IsMonopole he u η c)
    {x : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hx : linearization he u (fun y => (c.1 y).1.1) (fun y => (c.1 y).1.2) x = 0) : x = 0 :=
  (h.2.1 c hc).2.2.2.1 (hx.trans (map_zero _).symm)

/-- If there are no monopoles at all, a perturbation is suitable for the spin-c structure of a
smooth vector field without zeros exactly when it is a restricted perturbation. -/
theorem isSuitable_iff_of_forall_not_isMonopole
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (h : ∀ c : Configuration he, ¬ IsMonopole he u η c) :
    IsSuitable he u k η ↔ η ∈ restrictedPerturbations he u k :=
  ⟨fun hs => hs.1, fun hη =>
    ⟨hη, fun c hc => (h c hc).elim, ⟨∅, fun c hc => (h c hc).elim⟩, hu, hu0⟩⟩

/-- **The spin-c structure of a suitable perturbation.**  A perturbation is suitable only for a
vector field which is smooth and has no zeros, the fields which define spin-c structures. -/
theorem IsSuitable.contMDiff_and_ne_zero (h : IsSuitable he u k η) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
  h.2.2.2

/-- For a vector field with a zero no perturbation is suitable: for instance for the zero field
on a non-empty manifold, even when there are no monopoles at all and the conditions on the
moduli space hold for want of points. -/
theorem not_isSuitable_of_eq_zero {x : M} (hx : u x = 0) : ¬ IsSuitable he u k η :=
  fun h => h.2.2.2.2 x hx

/-- **The moduli space of a suitable perturbation is finite.**  For a suitable perturbation the
set of the gauge equivalence classes of monopoles, a subset of the quotient of the configurations
by gauge equivalence, is a finite set: the finitely many points of the source. -/
theorem IsSuitable.finite_image_quot (h : IsSuitable he u k η) :
    (Quot.mk (GaugeEquivalent he u) '' {c | IsMonopole he u η c}).Finite := by
  obtain ⟨-, -, ⟨R, hR⟩, -⟩ := h
  refine (R.finite_toSet.image (Quot.mk (GaugeEquivalent he u))).subset ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨r, hr, hcr⟩ := hR c hc
  exact ⟨r, hr, (Quot.sound hcr).symm⟩

/-- A suitable perturbation of Sobolev class `L²_{k+1}` is a suitable perturbation of class
`L²_k`: the Sobolev class enters only through the space of closed two-forms, which decreases
with `k`. -/
theorem IsSuitable.of_succ (h : IsSuitable he u (k + 1) η) : IsSuitable he u k η :=
  ⟨⟨closedTwoForms_succ_subset he k h.1.1, h.1.2⟩, h.2⟩

/-- If there are no monopoles at all, the count of monopoles for the spin-c structure of a
smooth vector field without zeros is `0`, and only `0`. -/
theorem isMonopoleCount_iff_of_forall_not_isMonopole
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (h : ∀ c : Configuration he, ¬ IsMonopole he u η c) (n : ℤ) :
    IsMonopoleCount he u η n ↔ n = 0 := by
  constructor
  · rintro ⟨-, -, hall⟩
    exact hall ∅ (fun r hr => (Finset.notMem_empty r hr).elim) fun c hc => (h c hc).elim
  · rintro rfl
    exact ⟨⟨hu, hu0⟩, ⟨∅, fun r hr => (Finset.notMem_empty r hr).elim, fun c hc => (h c hc).elim⟩,
      fun R hR _ => (Finset.sum_eq_zero fun r hr => (h r (hR r hr)).elim).symm⟩

/-- **The spin-c structure of a count.**  An integer is a count of monopoles only for a vector
field which is smooth and has no zeros, the fields which define spin-c structures: for a field
with a zero, or a field which is not smooth, no integer is a count, whatever the monopoles
are. -/
theorem IsMonopoleCount.contMDiff_and_ne_zero {n : ℤ} (h : IsMonopoleCount he u η n) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
  h.1

/-- For a vector field with a zero no integer is a count of monopoles: for instance for the zero
field on a non-empty manifold, although without monopoles the sum of the signs over the empty
set would be `0`. -/
theorem not_isMonopoleCount_of_eq_zero {x : M} (hx : u x = 0) (n : ℤ) :
    ¬ IsMonopoleCount he u η n :=
  fun h => h.1.2 x hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The fields of a frame have no zeros, and they are smooth: each of them defines a spin-c
structure. -/
theorem contMDiff_frame_and_frame_ne_zero (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, e j x⟩ : TangentBundle I M)) ∧ ∀ x, e j x ≠ 0 := by
  refine ⟨contMDiff_totalSpace_of_isLocalFrameOn he j, fun x h => ?_⟩
  have h1 := he.coeff_self (mem_univ x) j j
  rw [h, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

/-- **The count of monopoles is unique.**  On every manifold, for every frame, vector field and
perturbation, two counts of monopoles are equal: both are the sum of the signs over one and the
same set of representatives of the gauge equivalence classes of monopoles. -/
theorem IsMonopoleCount.unique {n n' : ℤ} (h : IsMonopoleCount he u η n)
    (h' : IsMonopoleCount he u η n') : n = n' := by
  obtain ⟨-, ⟨R, hR, hu⟩, hall⟩ := h
  exact (hall R hR hu).trans (h'.2.2 R hR hu).symm

/-- **Smooth closed forms on a closed three-manifold.**  On every compact Hausdorff
three-manifold without boundary and for every frame, the two-form with smooth components `c` in
the frame is a closed two-form of class `L²_k`, whatever `k`, exactly when the function
`∑ i, (e i (c i) + (div e i) * c i)` vanishes identically.  This function is the value on the
frame of the exterior derivative of the form, the divergence for the metric of the frame of the
vector field with components `c`; the divergences `div e i` of the frame fields are sums of
structure functions (`Manifold.frameDivergence`).  So for smooth forms closed in the weak sense
means closed, by the divergence theorem for the frame
(`Manifold.integral_frameDeriv_add_frameDivergence_smul`). -/
theorem frameTwoForm_mem_closedTwoForms_iff_of_contMDiff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {c : M → Fin 3 → ℝ}
    (hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => c x i) :
    frameTwoForm he c ∈ closedTwoForms he k ↔
      ∀ x, ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i) = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => c x i := fun i => (hc i).of_le (by simp)
  have hD : Continuous fun x =>
      ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hc1 i)
        le_rfl).add ((continuous_frameDivergence he i).mul (hc i).continuous)
  constructor
  · intro hη x
    have hae : ∀ᵐ x ∂frameVolume e,
        ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i) = 0 := by
      refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hD.locallyIntegrable
        fun w hw hcs => ?_
      have h1 := (integral_sum_frameDeriv_mul_eq_neg he hc1 hw hcs).2
      have h2 := (hη.2 w hw hcs).2
      simp only [frameTwoForm_apply_succ] at h2
      rw [h2] at h1
      simpa [smul_eq_mul] using (neg_eq_zero.1 h1.symm)
    have := isOpenPosMeasure_frameVolume he
    exact congrFun ((hD.ae_eq_iff_eq (frameVolume e) continuous_const).1 hae) x
  · intro h
    refine ⟨fun i j => memFrameL2Sobolev_frameTwoForm he
      (fun i => memFrameL2Sobolev_of_contMDiff he k (hc i)) i j, fun w hw hcs => ?_⟩
    simp only [frameTwoForm_apply_succ]
    obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg he hc1 hw hcs
    refine ⟨h1, ?_⟩
    rw [h2]
    simp [h]

/-- **Suitable perturbations do not depend on the orthonormal frame.**  Let `e` and
`e' i = ∑ j, A i j • e j` be smooth frames of a compact Hausdorff three-manifold without
boundary, with `A` a map into the rotation group `SO(3)`: the two frames are orthonormal for one
metric and define one orientation.  Then for every smooth vector field `u` without zeros a
perturbation is suitable for `e` if and only if it is suitable for `e'`.  The rotation of
configurations `(ψ, a) ↦ (rotQ A ψ, A (a - β))` is a bijection between the configuration spaces
of the two frames which carries monopoles to monopoles, gauge equivalent configurations to gauge
equivalent ones, and irreducible and non-degenerate configurations to such; and the restricted
perturbations of the two frames are the same. -/
theorem isSuitable_iff_of_frames_of_specialOrthogonalGroup [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSuitable he u k η ↔ IsSuitable he' u k η := by
  obtain ⟨-, hA, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨R, hR⟩ := exists_equiv_configuration_rotatedJet he he' hA hdet hu hu0
  have hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u η (R c) := fun c =>
    isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η (hR c)
  have hirr : ∀ c, IsIrreducible he u c ↔ IsIrreducible he' u (R c) := fun c =>
    isIrreducible_iff_of_rotatedJet he he' hA hdet u (hR c)
  have hnd : ∀ c, IsNondegenerate he u η c ↔ IsNondegenerate he' u η (R c) := fun c =>
    isNondegenerate_iff_of_rotatedJet he he' hA hdet hu hu0 η (hR c)
  have hge : ∀ c r, GaugeEquivalent he u c r ↔ GaugeEquivalent he' u (R c) (R r) := fun c r =>
    gaugeEquivalent_iff_of_rotatedJet he he' hA hdet u (hR c) (hR r)
  unfold IsSuitable
  rw [restrictedPerturbations_eq_of_rotation he he' hA hdet hu hu0 k]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))
  · constructor
    · intro h c' hc'
      obtain ⟨c, rfl⟩ := R.surjective c'
      have h1 := h c ((hmon c).2 hc')
      exact ⟨(hirr c).1 h1.1, (hnd c).1 h1.2⟩
    · intro h c hc
      have h1 := h (R c) ((hmon c).1 hc)
      exact ⟨(hirr c).2 h1.1, (hnd c).2 h1.2⟩
  · constructor
    · rintro ⟨S, hS⟩
      refine ⟨S.map R.toEmbedding, fun c' hc' => ?_⟩
      obtain ⟨c, rfl⟩ := R.surjective c'
      obtain ⟨r, hr, hcr⟩ := hS c ((hmon c).2 hc')
      exact ⟨R r, Finset.mem_map_of_mem _ hr, (hge c r).1 hcr⟩
    · rintro ⟨S', hS'⟩
      refine ⟨S'.map R.symm.toEmbedding, fun c hc => ?_⟩
      obtain ⟨r', hr', hcr⟩ := hS' (R c) ((hmon c).1 hc)
      refine ⟨R.symm r', Finset.mem_map_of_mem _ hr', (hge c (R.symm r')).2 ?_⟩
      rwa [R.apply_symm_apply]

/-- **The Seiberg-Witten count does not depend on the orthonormal frame.**  Let `e` and
`e' i = ∑ j, A i j • e j` be smooth frames of a compact Hausdorff three-manifold without
boundary, with `A` a map into the rotation group `SO(3)`: the two frames are orthonormal for one
metric and define one orientation.  Then for every smooth vector field `u` without zeros and
every perturbation `η` an integer is the count of `η`-monopoles for `e` if and only if it is the
count for `e'`: the rotation of configurations carries a set of representatives of the monopoles
of `e` modulo gauge to such a set for `e'`, and it preserves the signs.  So the count is that of
the metric, the orientation and the spin-c structure of `u`, not of the frame. -/
theorem isMonopoleCount_iff_of_frames_of_specialOrthogonalGroup [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    IsMonopoleCount he u η n ↔ IsMonopoleCount he' u η n := by
  obtain ⟨-, hA, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨R, hR⟩ := exists_equiv_configuration_rotatedJet he he' hA hdet hu hu0
  have hmon : ∀ c, IsMonopole he u η c ↔ IsMonopole he' u η (R c) := fun c =>
    isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η (hR c)
  have hge : ∀ c r, GaugeEquivalent he u c r ↔ GaugeEquivalent he' u (R c) (R r) := fun c r =>
    gaugeEquivalent_iff_of_rotatedJet he he' hA hdet u (hR c) (hR r)
  have hsign : ∀ c, monopoleSign he' u (R c) = monopoleSign he u c := fun c =>
    monopoleSign_eq_of_rotatedJet he he' hA hdet hu hu0 (hR c)
  -- sets of representatives are carried by the rotation
  have hQ : ∀ S : Finset (Configuration he),
      ((∀ r ∈ S, IsMonopole he u η r) ∧
        ∀ c, IsMonopole he u η c → ∃! r, r ∈ S ∧ GaugeEquivalent he u c r) ↔
      ((∀ r' ∈ S.map R.toEmbedding, IsMonopole he' u η r') ∧
        ∀ c', IsMonopole he' u η c' →
          ∃! r', r' ∈ S.map R.toEmbedding ∧ GaugeEquivalent he' u c' r') := by
    intro S
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun r' hr' => ?_, fun c' hc' => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hr'
        exact (hmon r).1 (h1 r hr)
      · obtain ⟨c, rfl⟩ := R.surjective c'
        obtain ⟨r, ⟨hr, hcr⟩, huniq⟩ := h2 c ((hmon c).2 hc')
        refine ⟨R r, ⟨Finset.mem_map_of_mem _ hr, (hge c r).1 hcr⟩, ?_⟩
        rintro r' ⟨hr', hcr'⟩
        obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.1 hr'
        exact congrArg R (huniq r₀ ⟨hr₀, (hge c r₀).2 hcr'⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨fun r hr => (hmon r).2 (h1 (R r) (Finset.mem_map_of_mem _ hr)), fun c hc => ?_⟩
      obtain ⟨r', ⟨hr', hcr'⟩, huniq⟩ := h2 (R c) ((hmon c).1 hc)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hr'
      refine ⟨r, ⟨hr, (hge c r).2 hcr'⟩, ?_⟩
      rintro r₁ ⟨hr₁, hcr₁⟩
      exact R.injective (huniq (R r₁) ⟨Finset.mem_map_of_mem _ hr₁, (hge c r₁).1 hcr₁⟩)
  have hsum : ∀ S : Finset (Configuration he),
      ∑ r' ∈ S.map R.toEmbedding, monopoleSign he' u r' = ∑ r ∈ S, monopoleSign he u r := by
    intro S
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun r _ => hsign r
  have hmap : ∀ S' : Finset (Configuration he'),
      (S'.map R.symm.toEmbedding).map R.toEmbedding = S' := by
    intro S'
    ext r'
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.1 hr
      simpa using hr₀
    · intro h
      refine Finset.mem_map.2 ⟨R.symm r', Finset.mem_map_of_mem _ h, ?_⟩
      simp
  unfold IsMonopoleCount
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro ⟨S, hS⟩
      exact ⟨S.map R.toEmbedding, (hQ S).1 hS⟩
    · rintro ⟨S', hS'⟩
      refine ⟨S'.map R.symm.toEmbedding, (hQ _).2 ?_⟩
      rw [hmap]
      exact hS'
  · constructor
    · intro h S' h1 h2
      have h3 := (hQ (S'.map R.symm.toEmbedding)).2 (by rw [hmap]; exact ⟨h1, h2⟩)
      rw [h _ h3.1 h3.2, ← hsum, hmap]
    · intro h S h1 h2
      have h3 := (hQ S).1 ⟨h1, h2⟩
      rw [h _ h3.1 h3.2, hsum]

/-- **The space `P_k (σ)` depends on the field only through its direction**: it is the same for
a positive multiple of the vector field, whatever the positive function. -/
theorem restrictedPerturbations_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ) {f : M → ℝ} (hf0 : ∀ x, 0 < f x) :
    restrictedPerturbations he (fun x => f x • u x) k = restrictedPerturbations he u k := by
  have hdir : direction he (fun x => f x • u x) = direction he u :=
    funext fun x => direction_smul he u f x (hf0 x)
  have hcurv : curvature he (fun x => f x • u x) = curvature he u := by
    unfold curvature
    simp only [hdir]
  unfold restrictedPerturbations
  simp only [hcurv]

/-- The notions of the count for a positive smooth multiple `f u` of the field `u` are those of
`u`: the equations, the gauge action, irreducibility, non-degeneracy and the signs. -/
theorem isMonopole_and_gaugeEquivalent_and_monopoleSign_smul
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 < f x) :
    ((ContMDiff I I.tangent ∞ (fun x => (⟨x, f x • u x⟩ : TangentBundle I M)) ∧
        ∀ x, f x • u x ≠ 0) =
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)) ∧
    IsMonopole he (fun x => f x • u x) = IsMonopole he u ∧
    GaugeEquivalent he (fun x => f x • u x) = GaugeEquivalent he u ∧
    IsIrreducible he (fun x => f x • u x) = IsIrreducible he u ∧
    IsNondegenerate he (fun x => f x • u x) = IsNondegenerate he u ∧
    monopoleSign he (fun x => f x • u x) = monopoleSign he u := by
  have hdir : direction he (fun x => f x • u x) = direction he u :=
    funext fun x => direction_smul he u f x (hf0 x)
  have key : ∀ (v : (x : M) → TangentSpace I x) (d : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ d →
      (∀ x, 0 < d x) →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0) →
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, d x • v x⟩ : TangentBundle I M)) ∧
        ∀ x, d x • v x ≠ 0) :=
    fun v d hd hd0 h => ⟨hd.smul_section h.1, fun x => smul_ne_zero (hd0 x).ne' (h.2 x)⟩
  have hs : (ContMDiff I I.tangent ∞ (fun x => (⟨x, f x • u x⟩ : TangentBundle I M)) ∧
      ∀ x, f x • u x ≠ 0) =
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) := by
    refine propext ⟨fun h => ?_, key u f hf hf0⟩
    have h' := key _ (fun x => (f x)⁻¹) (hf.inv₀ fun x => (hf0 x).ne')
      (fun x => inv_pos.2 (hf0 x)) h
    have hu : ∀ x, (f x)⁻¹ • f x • u x = u x := fun x => by
      rw [smul_smul, inv_mul_cancel₀ (hf0 x).ne', one_smul]
    simpa only [hu] using h'
  have hD : spinorDeriv he (fun x => f x • u x) = spinorDeriv he u := by
    unfold spinorDeriv
    simp only [hdir]
  have hdirac : dirac he (fun x => f x • u x) = dirac he u := by
    unfold dirac
    simp only [hD]
  have hcurv : curvature he (fun x => f x • u x) = curvature he u := by
    unfold curvature
    simp only [hdir]
  have hsw : seibergWittenAt he (fun x => f x • u x) = seibergWittenAt he u := by
    unfold seibergWittenAt
    simp only [hdir, hdirac, hcurv]
  have hmono : IsMonopole he (fun x => f x • u x) = IsMonopole he u := by
    unfold IsMonopole
    simp only [hsw]
  have himage : IsGaugeImage he (fun x => f x • u x) = IsGaugeImage he u := by
    unfold IsGaugeImage
    simp only [hdir]
  have hcarries : GaugeCarries he (fun x => f x • u x) = GaugeCarries he u := by
    unfold GaugeCarries
    simp only [hs, himage]
  have hequiv : GaugeEquivalent he (fun x => f x • u x) = GaugeEquivalent he u := by
    unfold GaugeEquivalent
    simp only [hcarries]
  have hirr : IsIrreducible he (fun x => f x • u x) = IsIrreducible he u := by
    unfold IsIrreducible
    simp only [hs, hcarries]
  have hlinS : linearizationSpinor he (fun x => f x • u x) = linearizationSpinor he u := by
    unfold linearizationSpinor
    simp only [hdir, hdirac]
  have hlinF : linearizationForm he (fun x => f x • u x) = linearizationForm he u := by
    unfold linearizationForm
    simp only [hdir]
  have hlinf : linearizationFunction he (fun x => f x • u x) = linearizationFunction he u := by
    unfold linearizationFunction
    simp only [hdir]
  have hsymb : linearizationSymbol he (fun x => f x • u x) = linearizationSymbol he u := by
    unfold linearizationSymbol
    simp only [hlinS, hlinF, hlinf]
  have hat : linearizationAt he (fun x => f x • u x) = linearizationAt he u := by
    unfold linearizationAt
    simp only [hsymb]
  have hlin : linearization he (fun x => f x • u x) = linearization he u := by
    unfold linearization
    simp only [hat]
  have hop : linearizationOperator he (fun x => f x • u x) = linearizationOperator he u := by
    unfold linearizationOperator
    simp only [hlin]
  have hnd : IsNondegenerate he (fun x => f x • u x) = IsNondegenerate he u := by
    unfold IsNondegenerate
    simp only [hmono, hirr, hlin]
  have hpath : linearizationPath he (fun x => f x • u x) = linearizationPath he u := by
    unfold linearizationPath
    simp only [hop]
  have hsign : monopoleSign he (fun x => f x • u x) = monopoleSign he u := by
    funext c
    have hP : (CompactSpace M ∧
        (ContMDiff I I.tangent ∞ (fun x => (⟨x, f x • u x⟩ : TangentBundle I M)) ∧
          ∀ x, f x • u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he (fun x => f x • u x) c) 0 1 n ∧
          Even n) ↔
        (CompactSpace M ∧ (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
          ∀ x, u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n ∧ Even n) := by
      rw [hs, hpath]
    unfold monopoleSign
    beta_reduce
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hP.1 h1) h2
    · exact absurd (hP.2 h2) h1
    · rfl
  exact ⟨hs, hmono, hequiv, hirr, hnd, hsign⟩

/-- **Suitability depends on the field only through its direction**: a perturbation is suitable
for a positive smooth multiple `f u` of the field exactly when it is suitable for `u`. -/
theorem isSuitable_smul_iff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 < f x) :
    IsSuitable he (fun x => f x • u x) k η ↔ IsSuitable he u k η := by
  obtain ⟨hs, hmono, hequiv, hirr, hnd, -⟩ :=
    isMonopole_and_gaugeEquivalent_and_monopoleSign_smul he u hf hf0
  unfold IsSuitable
  rw [restrictedPerturbations_smul he u k hf0, hs, hmono, hequiv, hirr, hnd]

/-- **The count depends on the field only through its direction**: an integer is the count for
a positive smooth multiple `f u` of the field exactly when it is the count for `u`. -/
theorem isMonopoleCount_smul_iff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, 0 < f x)
    {n : ℤ} : IsMonopoleCount he (fun x => f x • u x) η n ↔ IsMonopoleCount he u η n := by
  obtain ⟨hs, hmono, hequiv, -, -, hsign⟩ :=
    isMonopole_and_gaugeEquivalent_and_monopoleSign_smul he u hf hf0
  unfold IsMonopoleCount
  rw [hs, hmono, hequiv, hsign]

end General

section Cube

/-- On the flat cube a two-form whose components in the frame are continuously differentiable
functions of class `L²_k` with vanishing divergence `∑ i, e i (c i)` is a closed two-form of
class `L²_k`. -/
theorem frameTwoForm_mem_closedTwoForms_cube {k : ℕ} {c : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hc : ContDiff ℝ 1 c)
    (hS : ∀ i, MemFrameL2Sobolev isLocalFrameOn_cubeFrame k fun x => c x i)
    (hdiv : ∀ x, ∑ i, frameDeriv cubeFrame i (fun y => c y i) x = 0) :
    frameTwoForm isLocalFrameOn_cubeFrame c ∈ closedTwoForms isLocalFrameOn_cubeFrame k := by
  refine ⟨fun i j => memFrameL2Sobolev_frameTwoForm _ hS i j, fun w hw hcs => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_cubeFrame_sum_frameDeriv_mul hc hdiv hw hcs

/-- On the flat cube the forms with constant components in the frame are closed two-forms of
every Sobolev class. -/
theorem frameTwoForm_const_mem_closedTwoForms_cube (k : ℕ) (c₀ : Fin 3 → ℝ) :
    frameTwoForm isLocalFrameOn_cubeFrame (fun _ => c₀) ∈
      closedTwoForms isLocalFrameOn_cubeFrame k := by
  refine frameTwoForm_mem_closedTwoForms_cube contDiff_const
    (fun i => memFrameL2Sobolev_cubeFrame_const k (c₀ i)) fun x => ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [frameDeriv_cubeFrame]
  simp

/-- The two-form `θ • θ¹ ∧ θ²` of the flat cube, with `θ = arctan (x 0)` the flat coordinate
along the first field of the frame, is not closed: its exterior derivative is the volume form. -/
theorem frameTwoForm_arctan_notMem_closedTwoForms_cube (k : ℕ) :
    frameTwoForm isLocalFrameOn_cubeFrame (fun x => Pi.single 0 (Real.arctan (x 0))) ∉
      closedTwoForms isLocalFrameOn_cubeFrame k := by
  intro h
  obtain ⟨w, hw, hcs, hne⟩ := exists_integral_cubeFrame_frameDeriv_mul_arctan_ne_zero
  have h2 := (h.2 w hw hcs).2
  simp only [frameTwoForm_apply_succ, Fin.sum_univ_three] at h2
  refine hne ?_
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- On the flat cube the constant form `t • θ¹ ∧ θ²` is exact, the exterior derivative of the
one-form `-t θ¹ • θ²` of class `L²_1`, so it is not a restricted perturbation for the spin-c
structure of a field of the frame. -/
theorem frameTwoForm_single_notMem_restrictedPerturbations_cube (k : ℕ) (t : ℝ) (j : Fin 3) :
    frameTwoForm isLocalFrameOn_cubeFrame (fun _ => Pi.single 0 t) ∉
      restrictedPerturbations isLocalFrameOn_cubeFrame (cubeFrame j) k := by
  rintro ⟨-, h⟩
  have hA : ContDiff ℝ 1 fun x : Fin 3 → ℝ =>
      (Pi.single 2 (-t * Real.arctan (x 1)) : Fin 3 → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = 2
    · subst hi
      simp only [Pi.single_eq_same]
      exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 1))
    · simp only [Pi.single_eq_of_ne hi]
      exact contDiff_const
  have hd : ∀ (i : Fin 3) (x : Fin 3 → ℝ), frameDeriv cubeFrame i (fun x : Fin 3 → ℝ =>
      (Pi.single 2 (-t * Real.arctan (x 1)) : Fin 3 → ℝ)) x =
      if i = 1 then Pi.single 2 (-t) else 0 := by
    intro i x
    rw [frameDeriv_cubeFrame]
    have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => -t * Real.arctan (y 1))
        (-t • ((1 / (1 + x 1 ^ 2)) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) (f := fun y : Fin 3 → ℝ => y 1) x
        (Real.hasDerivAt_arctan (x 1)) (hasFDerivAt_apply 1 x)).const_mul (-t)
    have h5 : HasFDerivAt (fun y : Fin 3 → ℝ =>
        (Pi.single 2 (-t * Real.arctan (y 1)) : Fin 3 → ℝ))
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2).comp
          (-t • ((1 / (1 + x 1 ^ 2)) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)))) x :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp x h4
    rw [h5.fderiv]
    have hx : (1 : ℝ) + x 1 ^ 2 ≠ 0 := by positivity
    by_cases hi : i = 1
    · subst hi
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one, if_true,
        ContinuousLinearMap.single_apply]
      rw [← Pi.single_smul, smul_eq_mul]
      congr 1
      field_simp
    · simp [hi]
  have hC : ∀ x : Fin 3 → ℝ,
      ‖(Pi.single 2 (-t * Real.arctan (x 1)) : Fin 3 → ℝ)‖ ≤ |t| * 2 := by
    intro x
    rw [Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    rw [abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (x 1), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (x 1), Real.pi_le_four]
  have hC' : ∀ (i : Fin 3) (x : Fin 3 → ℝ), ‖frameDeriv cubeFrame i (fun x : Fin 3 → ℝ =>
      (Pi.single 2 (-t * Real.arctan (x 1)) : Fin 3 → ℝ)) x‖ ≤ |t| * 2 := by
    intro i x
    rw [hd]
    split_ifs
    · rw [Pi.norm_single, Real.norm_eq_abs, abs_neg]
      linarith [abs_nonneg t]
    · rw [norm_zero]
      positivity
  refine h ⟨cubeJet _ hA (|t| * 2) hC hC', ?_⟩
  filter_upwards [cubeJet_ae _ hA (|t| * 2) hC hC'] with x hx i
  rw [hx, curvature_frame, frameTwoForm_apply_succ]
  simp only [structureFunction_cubeFrame, zero_mul, Finset.sum_const_zero, sub_zero, hd]
  fin_cases i <;> simp

/-- On the flat cube the closed form `θ • θ¹ ∧ θ²`, with `θ = arctan (x 2)` the flat coordinate
along the third field of the frame, is exact, the exterior derivative of the one-form
`(θ² / 2) • θ¹` of class `L²_1`, so it is not a restricted perturbation for the spin-c
structure of a field of the frame. -/
theorem frameTwoForm_arctan_notMem_restrictedPerturbations_cube (k : ℕ) (j : Fin 3) :
    frameTwoForm isLocalFrameOn_cubeFrame (fun x => Pi.single 0 (Real.arctan (x 2))) ∉
      restrictedPerturbations isLocalFrameOn_cubeFrame (cubeFrame j) k := by
  rintro ⟨-, h⟩
  have hA : ContDiff ℝ 1 fun x : Fin 3 → ℝ =>
      (Pi.single 1 (1 / 2 * (Real.arctan (x 2) * Real.arctan (x 2))) : Fin 3 → ℝ) := by
    have h2 : ContDiff ℝ 1 fun x : Fin 3 → ℝ => Real.arctan (x 2) :=
      Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 2)
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = 1
    · subst hi
      simp only [Pi.single_eq_same]
      exact contDiff_const.mul (h2.mul h2)
    · simp only [Pi.single_eq_of_ne hi]
      exact contDiff_const
  have hb : ∀ x : Fin 3 → ℝ, |Real.arctan (x 2)| ≤ 2 := by
    intro x
    rw [abs_le]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (x 2), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (x 2), Real.pi_le_four]
  have hd : ∀ (i : Fin 3) (x : Fin 3 → ℝ), frameDeriv cubeFrame i (fun x : Fin 3 → ℝ =>
      (Pi.single 1 (1 / 2 * (Real.arctan (x 2) * Real.arctan (x 2))) : Fin 3 → ℝ)) x =
      if i = 2 then Pi.single 1 (Real.arctan (x 2)) else 0 := by
    intro i x
    rw [frameDeriv_cubeFrame]
    have h4 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.arctan (y 2))
        ((1 / (1 + x 2 ^ 2)) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) (f := fun y : Fin 3 → ℝ => y 2) x
        (Real.hasDerivAt_arctan (x 2)) (hasFDerivAt_apply 2 x)
    have h5 : HasFDerivAt (fun y : Fin 3 → ℝ =>
        (Pi.single 1 (1 / 2 * (Real.arctan (y 2) * Real.arctan (y 2))) : Fin 3 → ℝ))
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 1).comp
          ((1 / 2 : ℝ) • (Real.arctan (x 2) •
              ((1 / (1 + x 2 ^ 2)) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) +
            Real.arctan (x 2) •
              ((1 / (1 + x 2 ^ 2)) • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ))))) x :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp x
        ((h4.mul h4).const_mul (1 / 2))
    rw [h5.fderiv]
    have hx : (1 : ℝ) + x 2 ^ 2 ≠ 0 := by positivity
    by_cases hi : i = 2
    · subst hi
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one, if_true,
        ContinuousLinearMap.single_apply]
      rw [← Pi.single_smul, smul_eq_mul]
      congr 1
      field_simp
      ring
    · simp [hi]
  have hC : ∀ x : Fin 3 → ℝ,
      ‖(Pi.single 1 (1 / 2 * (Real.arctan (x 2) * Real.arctan (x 2))) : Fin 3 → ℝ)‖ ≤ 2 := by
    intro x
    rw [Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hb x
    have h2 := abs_nonneg (Real.arctan (x 2))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hC' : ∀ (i : Fin 3) (x : Fin 3 → ℝ), ‖frameDeriv cubeFrame i (fun x : Fin 3 → ℝ =>
      (Pi.single 1 (1 / 2 * (Real.arctan (x 2) * Real.arctan (x 2))) : Fin 3 → ℝ)) x‖ ≤ 2 := by
    intro i x
    rw [hd]
    split_ifs
    · rw [Pi.norm_single, Real.norm_eq_abs]
      exact hb x
    · rw [norm_zero]
      norm_num
  refine h ⟨cubeJet _ hA 2 hC hC', ?_⟩
  filter_upwards [cubeJet_ae _ hA 2 hC hC'] with x hx i
  rw [hx, curvature_frame, frameTwoForm_apply_succ]
  simp only [structureFunction_cubeFrame, zero_mul, Finset.sum_const_zero, sub_zero, hd]
  fin_cases i <;> simp

end Cube

section FlatSpace

/-- On flat space, which has infinite volume, a form with constant components in the frame of
the coordinate fields, not all zero, is not a closed two-form of any Sobolev class: its
components are not square integrable. -/
theorem frameTwoForm_const_notMem_closedTwoForms_stdFrame (c₀ : Fin 3 → ℝ) (hc₀ : c₀ ≠ 0)
    (k : ℕ) :
    frameTwoForm isLocalFrameOn_stdFrame (fun _ => c₀) ∉
      closedTwoForms isLocalFrameOn_stdFrame k := by
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc₀
  have h1 := (h.1 (i + 1) (i + 2)).memLp
  simp only [frameTwoForm_apply_succ] at h1
  rw [memLp_const_iff (by norm_num) (by norm_num), frameVolume_stdFrame] at h1
  rcases h1 with h1 | h1
  · exact hi h1
  · rw [measure_univ_of_isAddLeftInvariant] at h1
    exact lt_irrefl _ h1

/-- On flat space no configuration of class `L²_1` is a monopole for a perturbation with
constant components in the frame, not all zero, and the spin-c structure of a coordinate field:
the curvature equation would bound the configuration from below on a space of infinite
volume. -/
theorem not_isMonopole_frameTwoForm_const_stdFrame (j : Fin 3) (c₀ : Fin 3 → ℝ) (hc₀ : c₀ ≠ 0)
    (c : Configuration isLocalFrameOn_stdFrame) :
    ¬ IsMonopole isLocalFrameOn_stdFrame (stdFrame j)
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => c₀) c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc₀
  exact not_isMonopole_stdFrame_of_apply_eq_const j hi
    (fun x => frameTwoForm_apply_succ isLocalFrameOn_stdFrame (fun _ => c₀) x i) c

/-- On flat space a perturbation with constant components, not all zero, is not suitable,
although it has no monopoles at all: it is not a closed two-form of class `L²_k`. -/
theorem not_isSuitable_frameTwoForm_const_stdFrame (j : Fin 3) (c₀ : Fin 3 → ℝ) (hc₀ : c₀ ≠ 0)
    (k : ℕ) :
    ¬ IsSuitable isLocalFrameOn_stdFrame (stdFrame j) k
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => c₀) :=
  fun h => frameTwoForm_const_notMem_closedTwoForms_stdFrame c₀ hc₀ k h.1.1

/-- On flat space the count of monopoles of a perturbation with constant components, not all
zero, is `0` and only `0`: the moduli space is empty. -/
theorem isMonopoleCount_frameTwoForm_const_stdFrame_iff (j : Fin 3) (c₀ : Fin 3 → ℝ)
    (hc₀ : c₀ ≠ 0) (n : ℤ) :
    IsMonopoleCount isLocalFrameOn_stdFrame (stdFrame j)
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => c₀) n ↔ n = 0 :=
  isMonopoleCount_iff_of_forall_not_isMonopole
    (contMDiff_frame_and_frame_ne_zero isLocalFrameOn_stdFrame j).1
    (contMDiff_frame_and_frame_ne_zero isLocalFrameOn_stdFrame j).2
    (fun c => not_isMonopole_frameTwoForm_const_stdFrame j c₀ hc₀ c) n

end FlatSpace

section Torus

open Manifold.FlatTorus

/-- On the flat three-torus the forms with constant components in the coordinate frame are
closed two-forms of every Sobolev class. -/
theorem frameTwoForm_const_mem_closedTwoForms_torus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (c₀ : Fin 3 → ℝ) : frameTwoForm he (fun _ => c₀) ∈ closedTwoForms he k := by
  refine ⟨fun i j => memFrameL2Sobolev_frameTwoForm _
    (fun i => memFrameL2Sobolev_torusFrame k (f := fun _ => c₀ i) contDiff_const) i j,
    fun w hw _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  exact integral_torusFrame_sum_frameDeriv_mul_const c₀ hw

/-- **Closed two-forms of the flat three-torus in Fourier coefficients.**  The two-form with
components `c` in the coordinate frame, `c i` being its value on the fields `e (i + 1)` and
`e (i + 2)`, is a closed two-form of class `L²_k` if and only if every component is square
integrable with `|n|^(2k) |ĉ i n|²` summable over `n ∈ ℤ³`, and `∑ i, n i * ĉ i n = 0` for every
frequency `n`: the components are of the class `L²_k` of Fourier analysis, and the form is
closed as a distribution exactly when it is closed on Fourier coefficients. -/
theorem frameTwoForm_mem_closedTwoForms_torus_iff_summable
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (c : FlatTorus 3 → Fin 3 → ℝ) :
    frameTwoForm he c ∈ closedTwoForms he k ↔
      (∀ i, MemLp (fun q => c q i) 2 (haar 3) ∧ Summable fun n : Fin 3 → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) ^ k *
          ‖UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n‖ ^ 2) ∧
      ∀ n : Fin 3 → ℤ, ∑ i, (n i : ℂ) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n = 0 :=
  frameTwoForm_mem_closedTwoForms_torusFrame_iff he k c

/-- **The spaces of closed two-forms of class `L²_k` are all different.**  For every `k` there
is a two-form on the flat three-torus which is a closed two-form of class `L²_m` exactly for
`m ≤ k`: so the Sobolev class in the definition is seen, and the spaces decrease strictly
with `k`. -/
theorem exists_frameTwoForm_mem_closedTwoForms_torus_iff_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) :
    ∃ c : FlatTorus 3 → Fin 3 → ℝ, ∀ m : ℕ,
      frameTwoForm he c ∈ closedTwoForms he m ↔ m ≤ k :=
  exists_frameTwoForm_mem_closedTwoForms_torusFrame_iff_le he k

/-- **Restricted perturbations of the flat three-torus.**  For the spin-c structure of a
coordinate field of the flat three-torus, whose class `c(σ)` vanishes, a form with constant
components in the coordinate frame is a restricted perturbation exactly when it is not zero:
its cohomology class is then not zero, since its integral against a constant form is not. -/
theorem frameTwoForm_const_mem_restrictedPerturbations_torus_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (j : Fin 3) (c₀ : Fin 3 → ℝ) :
    frameTwoForm he (fun _ => c₀) ∈ restrictedPerturbations he (torusFrame j) k ↔ c₀ ≠ 0 := by
  constructor
  · rintro h rfl
    have h0 : frameTwoForm he (fun _ => (0 : Fin 3 → ℝ)) = 0 := frameTwoForm_zero _
    rw [h0] at h
    exact zero_notMem_restrictedPerturbations_frame _ j k h
  · intro hc₀
    refine ⟨frameTwoForm_const_mem_closedTwoForms_torus he k c₀, ?_⟩
    simp only [frameTwoForm_apply_succ]
    exact not_exists_curvature_add_const_torus j hc₀

/-- The restricted perturbation space of the flat three-torus is not empty: the form `θ¹ ∧ θ²`
belongs to it. -/
theorem frameTwoForm_single_mem_restrictedPerturbations_torus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (j : Fin 3) :
    frameTwoForm he (fun _ => Pi.single 0 1) ∈ restrictedPerturbations he (torusFrame j) k :=
  (frameTwoForm_const_mem_restrictedPerturbations_torus_iff he k j _).2 fun h => by
    have := congrFun h 0
    simp at this

/-- **The restricted perturbation space of the flat three-torus.**  For the spin-c structure of a
coordinate field, whose class `c(σ)` vanishes, the two-form with components `c` in the
coordinate frame, `c i` being its value on the fields `e (i + 1)` and `e (i + 2)`, is a
restricted perturbation if and only if it is a closed two-form of class `L²_k` and the integral
over the torus of one of its components is not zero.  For a closed form these three integrals
are its periods over the coordinate two-tori, so the condition says that the de Rham class of
the form is not zero, as in the source: a closed form of class `L²` all of whose periods vanish
is the exterior derivative of a one-form of class `L²_1`, and conversely. -/
theorem frameTwoForm_mem_restrictedPerturbations_torus_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (j : Fin 3) (c : FlatTorus 3 → Fin 3 → ℝ) :
    frameTwoForm he c ∈ restrictedPerturbations he (torusFrame j) k ↔
      frameTwoForm he c ∈ closedTwoForms he k ∧ ∃ i, ∫ q, c q i ∂haar 3 ≠ 0 :=
  frameTwoForm_mem_restrictedPerturbations_torusFrame_iff he j k c

/-- **The wall of the flat three-torus.**  For the spin-c structure of a coordinate field, an
arbitrary two-form `η` is a restricted perturbation if and only if it is a closed two-form of
class `L²_k` and one of its three periods, the integrals over the torus of its values on the
pairs `e (i + 1), e (i + 2)` of coordinate fields, is not zero.  So the wall, the closed
two-forms which are not restricted perturbations, is the linear subspace of the closed forms all
of whose periods vanish: it has codimension three, the first Betti number of the torus. -/
theorem mem_restrictedPerturbations_torus_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (j : Fin 3) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he (torusFrame j) k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠ 0 :=
  mem_restrictedPerturbations_torusFrame_iff he j k η

/-- **The wall of the flat three-torus, any spin-c structure.**  Let `u` be a vector field on the
flat three-torus such that the curvature form `F = F_{A₀} / i` of the base gauge field of its
spin-c structure, with the components `F (e (i + 1), e (i + 2))` in the coordinate frame, is a
closed two-form of class `L²`.  Then a two-form `η` is a restricted perturbation if and only if
it is a closed two-form of class `L²_k` and one of the three periods of `η + F` is not zero:
the de Rham class of `η` is not that of `-F`, which is `2 π c(σ)`, as in the source. -/
theorem mem_restrictedPerturbations_torus_iff_of_closed
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 ≠ 0 :=
  mem_restrictedPerturbations_torusFrame_iff_of_closed he u k hF η

/-- **The curvature form of the base gauge field is a closed two-form**, for every smooth nowhere
zero vector field `u` on the flat three-torus: the form `F = F_{A₀} / i` with the components
`F (e (i + 1), e (i + 2)) = -n · (e (i + 1) n × e (i + 2) n)`, the pull-back of minus the area
form of the unit sphere by the direction `n` of `u`, is a closed two-form of every Sobolev
class.  So `-F`, whose class is `2 π c(σ)`, is a closed two-form which is not a restricted
perturbation, for every spin-c structure of the torus. -/
theorem frameTwoForm_curvature_mem_closedTwoForms_torus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) :
    frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈ closedTwoForms he k :=
  frameTwoForm_curvature_mem_closedTwoForms_torusFrame he hu hu0 k

/-- **The wall of the flat three-torus, every spin-c structure.**  For every smooth nowhere zero
vector field `u` on the flat three-torus, a two-form `η` is a restricted perturbation if and
only if it is a closed two-form of class `L²_k` and one of the three periods of `η + F` is not
zero, where `F = F_{A₀} / i` is the curvature form of the base gauge field of `u`: the de Rham
class of `η` is not that of `-F`, which is `2 π c(σ)`, as in the source. -/
theorem mem_restrictedPerturbations_torus_iff_of_contMDiff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ)
    (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 ≠ 0 :=
  mem_restrictedPerturbations_torusFrame_iff_of_closed he u k
    (frameTwoForm_curvature_mem_closedTwoForms_torusFrame he hu hu0 0) η

/-- **The restricted perturbations of the flat three-torus are open.**  Let `u` be a vector field
on the flat three-torus whose base gauge field has a closed curvature form of class `L²`, as
every smooth nowhere zero vector field has.  For every restricted perturbation `η` there is
`δ > 0` such that every closed two-form `η'` of class `L²_k` whose components differ from those
of `η` by less than `δ` in the mean, that is in the norm of `L¹`, is a restricted perturbation.
The torus has volume one, so the distance in `L¹` is at most the distance in `L²` and in every
`L²_k`: the restricted perturbations are open in the closed two-forms of class `L²_k`, as in the
source for `b₁ > 0`. -/
theorem exists_pos_forall_mem_restrictedPerturbations_torus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) {η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ restrictedPerturbations he u k) :
    ∃ δ > 0, ∀ η' ∈ closedTwoForms he k,
      (∀ i, ∫ q, |η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        - η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]| ∂haar 3 < δ) →
      η' ∈ restrictedPerturbations he u k := by
  have hint : ∀ {m : ℕ} {ζ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ},
      ζ ∈ closedTwoForms he m → ∀ i : Fin 3,
      Integrable (fun q => ζ q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) := by
    intro m ζ hζ i
    have h := (hζ.1 (i + 1) (i + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  have hFint : ∀ i : Fin 3,
      Integrable (fun q => curvature he u q 0 0 (i + 1) (i + 2)) (haar 3) := by
    intro i
    have h := hint hF i
    simpa only [frameTwoForm_apply_succ] using h
  obtain ⟨hcl, i, hi⟩ := (mem_restrictedPerturbations_torus_iff_of_closed he u k hF η).1 hη
  refine ⟨_, abs_pos.2 hi, fun η' hη' hd => ?_⟩
  refine (mem_restrictedPerturbations_torus_iff_of_closed he u k hF η').2 ⟨hη', i, ?_⟩
  have hsplit : ∫ q, (η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
      + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 =
      ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 +
      ∫ q, (η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        - η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) ∂haar 3 := by
    have h1 : Integrable (fun q => η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        + curvature he u q 0 0 (i + 1) (i + 2)) (haar 3) := (hint hcl i).add (hFint i)
    have h2 : Integrable (fun q => η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        - η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) :=
      (hint hη' i).sub (hint hcl i)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    ring
  have hle : |∫ q, (η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
      - η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) ∂haar 3| <
      |∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3| :=
    lt_of_le_of_lt (abs_integral_le_integral_abs) (hd i)
  rw [hsplit]
  intro h0
  have h1 : ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
      + curvature he u q 0 0 (i + 1) (i + 2)) ∂haar 3 =
      -∫ q, (η' q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
        - η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) ∂haar 3 := by linarith
  rw [h1, abs_neg] at hle
  exact lt_irrefl _ hle

/-- **The restricted perturbations of the flat three-torus are dense.**  Let `u` be a vector
field on the flat three-torus whose base gauge field has a closed curvature form of class `L²`,
as every smooth nowhere zero vector field has.  Every closed two-form `η` of class `L²_k`
becomes a restricted perturbation after adding a multiple `t • θ¹ ∧ θ²` of a form with constant
components, with `|t|` as small as one likes: so the restricted perturbations are dense in the
closed two-forms of class `L²_k`, for every norm, as in the source for `b₁ > 0`. -/
theorem exists_abs_lt_add_smul_mem_restrictedPerturbations_torus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm he (fun x i => curvature he u x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms he 0) {η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧
      η + t • frameTwoForm he (fun _ => Pi.single 0 1) ∈ restrictedPerturbations he u k := by
  have hω : frameTwoForm he (fun _ => Pi.single (0 : Fin 3) (1 : ℝ)) ∈ closedTwoForms he k :=
    frameTwoForm_const_mem_closedTwoForms_torus he k _
  have hint : Integrable (fun q => η q ![torusFrame ((0 : Fin 3) + 1) q,
      torusFrame ((0 : Fin 3) + 2) q] + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2))
      (haar 3) := by
    have h := (hη.1 ((0 : Fin 3) + 1) (0 + 2)).memLp
    have h' := (hF.1 ((0 : Fin 3) + 1) (0 + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h h'
    simp only [frameTwoForm_apply_succ] at h'
    exact (h.integrable (by norm_num)).add (h'.integrable (by norm_num))
  have key : ∀ t : ℝ, ∫ q, ((η + t • frameTwoForm he (fun _ => Pi.single (0 : Fin 3) (1 : ℝ))) q
      ![torusFrame ((0 : Fin 3) + 1) q, torusFrame ((0 : Fin 3) + 2) q]
      + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2)) ∂haar 3 =
      ∫ q, (η q ![torusFrame ((0 : Fin 3) + 1) q, torusFrame ((0 : Fin 3) + 2) q]
        + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2)) ∂haar 3 + t := by
    intro t
    have h0 : (fun q => (η + t • frameTwoForm he (fun _ => Pi.single (0 : Fin 3) (1 : ℝ))) q
        ![torusFrame ((0 : Fin 3) + 1) q, torusFrame ((0 : Fin 3) + 2) q]
        + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2)) = fun q =>
        (η q ![torusFrame ((0 : Fin 3) + 1) q, torusFrame ((0 : Fin 3) + 2) q]
          + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2)) + t := by
      funext q
      have h1 := frameTwoForm_apply_succ he (fun _ => Pi.single (0 : Fin 3) (1 : ℝ)) q 0
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, h1, Pi.single_eq_same]
      ring
    rw [h0, integral_add hint (integrable_const t)]
    simp
  set P := ∫ q, (η q ![torusFrame ((0 : Fin 3) + 1) q, torusFrame ((0 : Fin 3) + 2) q]
    + curvature he u q 0 0 ((0 : Fin 3) + 1) (0 + 2)) ∂haar 3 with hP
  have hmem : ∀ t : ℝ, P + t ≠ 0 →
      η + t • frameTwoForm he (fun _ => Pi.single 0 1) ∈ restrictedPerturbations he u k := by
    intro t ht
    refine (mem_restrictedPerturbations_torus_iff_of_closed he u k hF _).2
      ⟨add_mem_closedTwoForms hη (smul_mem_closedTwoForms t hω), 0, ?_⟩
    rw [key t]
    exact ht
  by_cases h2 : P + ε / 2 = 0
  · refine ⟨ε / 3, by rw [abs_of_pos (by positivity)]; linarith, hmem _ ?_⟩
    intro h3
    linarith
  · exact ⟨ε / 2, by rw [abs_of_pos (by positivity)]; linarith, hmem _ h2⟩

/-- On the flat three-torus the multiples of the curvature form `F = F_{A₀} / i` of the base gauge
field of the spin-c structure of the pillowcase field
`cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2` are closed two-forms of every Sobolev class. -/
theorem smul_frameTwoForm_pillowCurvature_mem_closedTwoForms
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (t : ℝ) : t • frameTwoForm he pillowCurvature ∈ closedTwoForms he k :=
  ⟨memFrameL2Sobolev_smul_frameTwoForm_pillowCurvature k t,
    fun _ hw hcs => integral_sum_frameDeriv_mul_smul_frameTwoForm_pillowCurvature t hw hcs⟩

/-- **Restricted perturbations for a spin-c structure of non-zero class.**  On the flat
three-torus take the spin-c structure of the pillowcase field
`cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2`, whose direction maps the two-torus of the first
two coordinates onto the sphere with a Jacobian which is nowhere negative and not identically
zero, and let `F = F_{A₀} / i` be the curvature form of its base gauge field.  The multiple
`t F` is a restricted perturbation exactly when `t ≠ -1`: the class of `F` is `-2 π c(σ)`, which
is not zero, and for `-F` the base gauge field is a reducible monopole.  In particular `F`
itself is a restricted perturbation and `-F` is not: the sign and the presence of the reference
curvature in `F_A = F_{A₀} + i d a` are seen. -/
theorem smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (t : ℝ) :
    t • frameTwoForm he pillowCurvature ∈ restrictedPerturbations he pillowField k ↔ t ≠ -1 := by
  constructor
  · rintro ⟨-, h⟩ rfl
    exact h ((exists_curvature_pillowField_add_smul_frameTwoForm_iff (-1)).2 rfl)
  · intro ht
    exact ⟨smul_frameTwoForm_pillowCurvature_mem_closedTwoForms he k t,
      fun h => ht ((exists_curvature_pillowField_add_smul_frameTwoForm_iff t).1 h)⟩

/-- For the spin-c structure of the pillowcase field on the flat three-torus the zero form is a
restricted perturbation, unlike for the spin-c structure of a coordinate field: the class
`c(σ)` is not zero, no gauge field is flat, and the unperturbed equations have no reducible
solutions. -/
theorem zero_mem_restrictedPerturbations_pillowField
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) :
    (0 : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) ∈
      restrictedPerturbations he pillowField k := by
  have h := (smul_frameTwoForm_pillowCurvature_mem_restrictedPerturbations_iff he k 0).2
    (by norm_num)
  rwa [zero_smul] at h

/-- **The wall of the pillowcase field.**  On the flat three-torus, for the spin-c structure of
the pillowcase field, an arbitrary two-form `η` is a restricted perturbation if and only if it
is a closed two-form of class `L²_k` whose three periods, the integrals over the torus of its
values on the pairs `e (i + 1), e (i + 2)` of coordinate fields, are not `0`, `0` and the
integral of the Jacobian of the direction of the field (`SeibergWitten.pillowJacobian`), which
is positive.  These are the periods of `-F`, the form of the class `2 π c(σ)`: the wall is an
affine subspace of codimension three of the closed forms, and it does not pass through zero. -/
theorem mem_restrictedPerturbations_pillowField_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations he pillowField k ↔
      η ∈ closedTwoForms he k ∧
        ∃ i, ∫ q, η q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠
          if i = 2 then ∫ q, pillowJacobian q ∂haar 3 else 0 :=
  mem_restrictedPerturbations_pillowField_iff_exists_integral_ne he k η

/-- **No count on the wall.**  For the unperturbed equations on the flat three-torus, with the
spin-c structure of a coordinate field, no integer is a count of monopoles: the reducible
monopoles with constant one-forms `t • θ⁰`, `t` a natural number, are pairwise not gauge
equivalent (a gauge transformation changes the one-form by a closed form with periods in
`4 π ℤ`), so no finite set contains a representative of every gauge equivalence class.  The
zero perturbation is not suitable. -/
theorem not_isMonopoleCount_zero_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (n : ℤ) : ¬ IsMonopoleCount he (torusFrame 2) 0 n := by
  rintro ⟨-, ⟨R, -, hcl⟩, -⟩
  have hex : ∀ t : ℕ, ∃ c : Configuration he,
      ∀ᵐ q ∂haar 3, (c.1 q).1 = ((0 : ℍ[ℝ]), (Pi.single 0 (t : ℝ) : Fin 3 → ℝ)) :=
    fun t => (configuration_torusFrame_const _ 0 _).1
  choose c hc using hex
  have hmono : ∀ t, IsMonopole he (torusFrame 2) 0 (c t) :=
    fun t => (isMonopole_zero_torusFrame_const_iff (hc t)).2 rfl
  have hrep : ∀ t, ∃ r, r ∈ R ∧ GaugeEquivalent he (torusFrame 2)
      (c t) r := fun t => (hcl (c t) (hmono t)).exists
  choose r hr using hrep
  obtain ⟨t, -, t', -, hne, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := r) (t := (R : Set (Configuration he)))
    (fun t _ => (hr t).1) R.finite_toSet
  obtain ⟨γ, hγ, hcar⟩ := (hr t).2
  obtain ⟨γ', hγ', hcar'⟩ := (hr t').2
  rw [← heq] at hcar'
  have hdiff : ∀ᵐ q ∂haar 3, ((c t).1 q).1.2 0 - ((c t').1 q).1.2 0 = (t : ℝ) - t' := by
    filter_upwards [hc t, hc t'] with q hq hq'
    rw [hq, hq']
    simp
  obtain ⟨m, hm⟩ := exists_int_of_isGaugeImage_torusFrame hγ hγ' hcar.2 hcar'.2 hdiff
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h0 : (t : ℝ) = t' := by
      simpa [sub_eq_zero] using hm
    exact hne (by exact_mod_cast h0)
  refine irrational_pi.ne_rat (((t : ℚ) - t') / (4 * m)) ?_
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  push_cast
  rw [hm]
  field_simp

/-- The constant configuration of the flat three-torus with the real spinor `t` and the base
gauge field takes its value almost everywhere. -/
theorem torusConstJet_smul_one_ae (t : ℝ) :
    ∀ᵐ q ∂haar 3,
      ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 q).1 =
        ((t : ℍ[ℝ]), 0) := by
  have h := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  rw [ae_frameVolume_torusFrame] at h
  filter_upwards [h] with q hq
  rw [hq]
  refine Prod.ext ?_ rfl
  ext <;> simp

/-- **A monopole on a closed manifold.**  On the flat three-torus with the spin-c structure of
the third coordinate field, a configuration with the constant real spinor `t` and the base gauge
field is a monopole for the perturbation `(t² / 4) • θ⁰ ∧ θ¹`. -/
theorem isMonopole_frameTwoForm_torusFrame_of_ae_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {t : ℝ} {c : Configuration he} (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = ((t : ℍ[ℝ]), 0)) :
    IsMonopole he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) c := by
  refine (isMonopole_torusFrame_const_iff _ hc).2 ⟨clifford_zero_left _, ae_of_all _ fun q k => ?_⟩
  rw [frameTwoForm_apply_succ]
  fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- **The moduli space of a closed manifold is one point.**  On the flat three-torus with the
spin-c structure of the third coordinate field and the perturbation `(t² / 4) • θ⁰ ∧ θ¹`,
`t ≠ 0`, every monopole of class `L²_1` is gauge equivalent to any configuration with the
constant real spinor `t` and the base gauge field.  By the Weitzenböck formula the spinor `ψ` of
a monopole is parallel with `ψ k star ψ = t² k`, and `(ψ.re - i ψ.imK) / t` is a gauge
transformation of class `L²_2` carrying it to the constant `t`. -/
theorem gaugeEquivalent_of_isMonopole_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {t : ℝ} (ht : t ≠ 0) {c c₁ : Configuration he}
    (hc : IsMonopole he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) c)
    (hc₁ : ∀ᵐ q ∂haar 3, (c₁.1 q).1 = ((t : ℍ[ℝ]), 0)) :
    GaugeEquivalent he (torusFrame 2) c c₁ := by
  obtain ⟨γ, hγ, hcar⟩ := exists_isGaugeImage_of_isMonopole_torusFrame ht
    (ae_of_all _ fun q k => frameTwoForm_apply_succ he _ q k) hc hc₁
  exact ⟨γ, hγ, ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩, hcar⟩

/-- **The sum of the signs does not depend on the representatives.**  On the flat three-torus
with the spin-c structure of the third coordinate field, for every perturbation, the sums of the
signs over two finite sets of monopoles, each with exactly one monopole in every gauge
equivalence class, are equal: the two sets correspond bijectively, and gauge equivalent
configurations have the same sign. -/
theorem sum_monopoleSign_eq_of_representatives_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {R R' : Finset (Configuration he)}
    (hR : ∀ r ∈ R, IsMonopole he (torusFrame 2) η r)
    (hu : ∀ c : Configuration he, IsMonopole he (torusFrame 2) η c →
      ∃! r, r ∈ R ∧ GaugeEquivalent he (torusFrame 2) c r)
    (hR' : ∀ r ∈ R', IsMonopole he (torusFrame 2) η r)
    (hu' : ∀ c : Configuration he, IsMonopole he (torusFrame 2) η c →
      ∃! r, r ∈ R' ∧ GaugeEquivalent he (torusFrame 2) c r) :
    ∑ r ∈ R, monopoleSign he (torusFrame 2) r = ∑ r ∈ R', monopoleSign he (torusFrame 2) r := by
  have heq := gaugeEquivalent_torusFrame_equivalence he
    ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩
  have hex : ∀ r ∈ R, ∃ r', r' ∈ R' ∧ GaugeEquivalent he (torusFrame 2) r r' :=
    fun r hr => (hu' r (hR r hr)).exists
  choose! f hf using hex
  refine Finset.sum_bij (fun r _ => f r) (fun r hr => (hf r hr).1) ?_ ?_ ?_
  · intro r₁ h₁ r₂ h₂ h12
    have e1 : GaugeEquivalent he (torusFrame 2) r₁ r₂ :=
      heq.trans (hf r₁ h₁).2 (h12 ▸ heq.symm (hf r₂ h₂).2)
    exact (hu r₁ (hR r₁ h₁)).unique ⟨h₁, heq.refl r₁⟩ ⟨h₂, e1⟩
  · intro r' hr'
    obtain ⟨r, hr, hrr⟩ := (hu r' (hR' r' hr')).exists
    exact ⟨r, hr, (hu' r (hR r hr)).unique (hf r hr) ⟨hr', heq.symm hrr⟩⟩
  · intro r hr
    obtain ⟨γ, hcar⟩ := (hf r hr).2
    exact (monopoleSign_eq_of_gaugeCarries he hcar.1 hcar).symm

/-- **The count of monopoles is the sum over one set of representatives.**  On the flat
three-torus with the spin-c structure of the third coordinate field, for every perturbation, an
integer is a count of monopoles exactly when it is the sum of the signs over some finite set of
monopoles with exactly one in every gauge equivalence class: the sum is the same for all such
sets, so the count may be computed on any one of them. -/
theorem isMonopoleCount_torusFrame_iff_exists
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ} (n : ℤ) :
    IsMonopoleCount he (torusFrame 2) η n ↔
      ∃ R : Finset (Configuration he), (∀ r ∈ R, IsMonopole he (torusFrame 2) η r) ∧
        (∀ c : Configuration he, IsMonopole he (torusFrame 2) η c →
          ∃! r, r ∈ R ∧ GaugeEquivalent he (torusFrame 2) c r) ∧
        n = ∑ r ∈ R, monopoleSign he (torusFrame 2) r := by
  constructor
  · rintro ⟨-, ⟨R, hR, hu⟩, hall⟩
    exact ⟨R, hR, hu, hall R hR hu⟩
  · rintro ⟨R, hR, hu, rfl⟩
    exact ⟨contMDiff_frame_and_frame_ne_zero he 2, ⟨R, hR, hu⟩, fun R' hR' hu' =>
      sum_monopoleSign_eq_of_representatives_torusFrame hR hu hR' hu'⟩

/-- **A count of monopoles on a closed manifold.**  On the flat three-torus with the spin-c
structure of the third coordinate field and the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, the integer
`1` is a count of monopoles: the moduli space is the single point of the constant spinor `1`
with the base gauge field, whose sign is `+1`. -/
theorem isMonopoleCount_frameTwoForm_torusFrame_one
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    IsMonopoleCount he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) 1 := by
  have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
      frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
  have hc₁ : (torusConstJet (d := 3) (((1 : ℝ) • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) =
      torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)) := by rw [one_smul]
  have hae := torusConstJet_smul_one_ae 1
  rw [hc₁] at hae
  rw [hη, isMonopoleCount_torusFrame_iff_exists]
  refine ⟨{torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))}, fun r hr => ?_, fun c hc => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hr]
    exact isMonopole_frameTwoForm_torusFrame_of_ae_eq he hae
  · exact ⟨_, ⟨Finset.mem_singleton_self _,
      gaugeEquivalent_of_isMonopole_frameTwoForm_torusFrame he one_ne_zero hc hae⟩,
      fun r hr => Finset.mem_singleton.mp hr.1⟩
  · rw [Finset.sum_singleton, monopoleSign_torusConstJet_one]

/-- **A suitable perturbation on a closed manifold.**  On the flat three-torus with the spin-c
structure of the third coordinate field, the perturbation `(t² / 4) • θ⁰ ∧ θ¹` with
`0 < |t| ≤ 1` is suitable: it is a restricted perturbation, its moduli space is the single point
of the constant spinor `t`, and every monopole is irreducible (its spinor has modulus `|t|`) and
non-degenerate (the constant one is, and non-degeneracy is invariant under the gauge group). -/
theorem isSuitable_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) {t : ℝ} (ht : t ≠ 0) (ht1 : |t| ≤ 1) :
    IsSuitable he (torusFrame 2) k (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) := by
  have hcl : ∀ c : Configuration he, IsMonopole he (torusFrame 2)
      (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) c → GaugeEquivalent he (torusFrame 2) c
        (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) := fun c hc =>
    gaugeEquivalent_of_isMonopole_frameTwoForm_torusFrame he ht hc (torusConstJet_smul_one_ae t)
  refine ⟨?_, fun c hc => ?_, ⟨{torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))},
    fun c hc => ⟨_, Finset.mem_singleton_self _, hcl c hc⟩⟩, contMDiff_frame_and_frame_ne_zero he 2⟩
  · refine (frameTwoForm_const_mem_restrictedPerturbations_torus_iff he k 2 _).2 fun h => ?_
    have h2 := congrFun h 2
    simp at h2
    exact ht h2
  · obtain ⟨γ, hcar⟩ := hcl c hc
    refine ⟨(isIrreducible_torusFrame_iff _ hcar.2.1 c).2 fun h0 => ?_,
      (isNondegenerate_iff_of_gaugeCarries he hcar.1 hcar).1
        (isNondegenerate_torusConstJet_smul ht1 ht)⟩
    obtain ⟨-, -, dγ, -, hae⟩ := hcar
    rw [ae_frameVolume_torusFrame] at hae
    have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
    obtain ⟨q, h1, h2, h3⟩ := (h0.and (hae.and (torusConstJet_smul_one_ae t))).exists
    rw [h1, spinorSMul_zero, h3] at h2
    have h4 := congrArg (fun x : ℍ[ℝ] => x.re) h2.1
    simp at h4
    exact ht h4

/-- **The count of monopoles on a closed manifold.**  On the flat three-torus with the spin-c
structure of the third coordinate field and the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, the
Seiberg-Witten count is `1` and only `1`: every set of representatives of the moduli space is
a single monopole, gauge equivalent to the constant spinor `1`, and its sign is `+1` because the
sign is invariant under the gauge group. -/
theorem isMonopoleCount_frameTwoForm_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (n : ℤ) :
    IsMonopoleCount he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) n ↔ n = 1 := by
  refine ⟨?_, fun h => h ▸ isMonopoleCount_frameTwoForm_torusFrame_one he⟩
  have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
      frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
  have hc₁ : (torusConstJet (d := 3) (((1 : ℝ) • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) =
      torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)) := by rw [one_smul]
  have hae := torusConstJet_smul_one_ae 1
  rw [hc₁] at hae
  rw [hη, isMonopoleCount_torusFrame_iff_exists]
  rintro ⟨R, hR, huniq, rfl⟩
  obtain ⟨r₀, ⟨hr₀, γ, hcar⟩, hu⟩ :=
    huniq _ (isMonopole_frameTwoForm_torusFrame_of_ae_eq he hae)
  have hReq : R = {r₀} := by
    ext r
    rw [Finset.mem_singleton]
    refine ⟨fun hr => hu r ⟨hr, (gaugeEquivalent_torusFrame_equivalence he
        ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩).symm
      (gaugeEquivalent_of_isMonopole_frameTwoForm_torusFrame he one_ne_zero (hR r hr) hae)⟩,
      fun h => h ▸ hr₀⟩
  rw [hReq, Finset.sum_singleton, monopoleSign_eq_of_gaugeCarries he hcar.1 hcar,
    monopoleSign_torusConstJet_one]

/-- **A suitable perturbation and its count.**  On the flat three-torus with the spin-c structure
of the third coordinate field, the perturbation `(1 / 4) • θ⁰ ∧ θ¹` is suitable, of every Sobolev
class, and its Seiberg-Witten count is `1` and only `1`. -/
theorem isSuitable_and_isMonopoleCount_iff_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (k : ℕ) :
    IsSuitable he (torusFrame 2) k (frameTwoForm he fun _ => ![0, 0, 1 / 4]) ∧
      ∀ n : ℤ, IsMonopoleCount he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) n ↔
        n = 1 := by
  refine ⟨?_, isMonopoleCount_frameTwoForm_torusFrame_iff he⟩
  have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
      frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
  rw [hη]
  exact isSuitable_frameTwoForm_torusFrame he k one_ne_zero (by norm_num)

/-- **A suitable perturbation has a count of monopoles, and only one.**  On the flat three-torus
with the spin-c structure of the third coordinate field, for a suitable perturbation there is
exactly one integer which is a count of monopoles: finiteness of the moduli space gives a finite
set of monopoles with exactly one in every gauge equivalence class, and the sum of the signs
does not depend on this set. -/
theorem IsSuitable.existsUnique_isMonopoleCount_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {k : ℕ} {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsSuitable he (torusFrame 2) k η) :
    ∃! n : ℤ, IsMonopoleCount he (torusFrame 2) η n := by
  classical
  have heq := gaugeEquivalent_torusFrame_equivalence he
    ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩
  obtain ⟨-, -, ⟨R₀, hR₀⟩, -⟩ := h
  -- the monopoles in the class of `r`, and a monopole chosen in each class
  let cls : Configuration he → Set (Configuration he) := fun r =>
    {c | IsMonopole he (torusFrame 2) η c ∧ GaugeEquivalent he (torusFrame 2) c r}
  let g : Set (Configuration he) → Configuration he := fun A =>
    if hA : A.Nonempty then hA.some else 0
  have hg : ∀ r, (cls r).Nonempty → g (cls r) ∈ cls r := by
    intro r hr
    simp only [g, dif_pos hr]
    exact hr.some_mem
  have hcls : ∀ r₁ r₂, GaugeEquivalent he (torusFrame 2) r₁ r₂ → cls r₁ = cls r₂ := by
    intro r₁ r₂ h12
    ext c
    exact ⟨fun hc => ⟨hc.1, heq.trans hc.2 h12⟩, fun hc => ⟨hc.1, heq.trans hc.2 (heq.symm h12)⟩⟩
  have hcount : IsMonopoleCount he (torusFrame 2) η
      (∑ r ∈ (R₀.filter fun r => (cls r).Nonempty).image fun r => g (cls r),
        monopoleSign he (torusFrame 2) r) := by
    refine (isMonopoleCount_torusFrame_iff_exists _).2 ⟨_, fun r' hr' => ?_, fun c hc => ?_, rfl⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      exact (hg r (Finset.mem_filter.mp hr).2).1
    · obtain ⟨r, hr, hcr⟩ := hR₀ c hc
      have hne : (cls r).Nonempty := ⟨c, hc, hcr⟩
      refine ⟨g (cls r), ⟨Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hne⟩, rfl⟩,
        heq.trans hcr (heq.symm (hg r hne).2)⟩, ?_⟩
      rintro r' ⟨hr', hcr'⟩
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hr'
      have hne₂ := (Finset.mem_filter.mp hr₂).2
      have e : GaugeEquivalent he (torusFrame 2) r₂ r :=
        heq.trans (heq.symm (hg r₂ hne₂).2) (heq.trans (heq.symm hcr') hcr)
      rw [hcls r₂ r e]
  exact ⟨_, hcount, fun n hn => hn.unique hcount⟩

end Torus

end SeibergWitten
