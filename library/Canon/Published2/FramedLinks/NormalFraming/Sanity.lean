/-
Tests for links framed by normal vector fields and for their ribbons.
-/
import Canon.Published2.FramedLinks.NormalFraming
import Canon.Export.Skein.NormalField.Sanity
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Skein.FramedCurve

/-!
# Tests for framings by normal vector fields

* In a normed space, such as `ℝ³`, the links framed by normal fields are the framed links of
  `Knot.FramedLink`: curves with a periodic, nowhere tangent family of vectors.
* In every manifold the links framed by normal fields are, without the numbers of the components
  and the parameters, the oriented framed links of `Lasagna.OrientedFramedLink`.
* The unit circle is framed by the vertical field, but neither by its velocity, nor by a field that
  changes from one turn to the next, nor by the zero field.
* In every manifold each framed link made of annuli is a ribbon of a link framed by a normal field,
  and every field with a ribbon is a normal framing of the centre lines of the ribbon.
* The narrow bands along a framed link of a normed space are ribbons of it, with the field scaled
  by the width, and the cylinder over the unit circle is a ribbon of the vertical field, but not of
  a field with a horizontal vector.
-/

namespace Published2.FramedLinks.NormalFramingSanity

open scoped Manifold ContDiff
open Skein Export.NormalFieldSanity

noncomputable section

/-! ### Framed links of a normed space -/

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **In a normed space** the fields with the vectors `v i t` frame the link `K` exactly when `K`
with these vectors is a framed link of the space. -/
theorem isNormalFraming_field_iff (K : Knot.Link 𝓘(ℝ, F) F n) (v : Fin n → ℝ → F) :
    IsNormalFraming K (fun i => field (K i) (v i)) ↔
      ∃ L : Knot.FramedLink F n, L.toLink = K ∧ L.framing = v := by
  constructor
  · intro h
    have h' := fun i => (isNormalField_field_iff _ _).1 (h i).2
    refine ⟨⟨K, v, fun i => (h' i).2.1, fun i t => ?_, fun i t c hc => ?_⟩, rfl, rfl⟩
    · exact congrArg (fun x : TangentBundle 𝓘(ℝ, F) F => (x.2 : F)) ((h i).1 t)
    · exact (LinearIndependent.pair_iff' (((h' i).2.2 t).ne_zero 0)).1 ((h' i).2.2 t) c hc.symm
  · rintro ⟨L, rfl, rfl⟩ i
    refine ⟨fun t => ?_, (isNormalField_field_iff _ _).2
      ⟨L.toLink.contDiff i, L.contDiff_framing i, fun t => L.linearIndependent_deriv_framing i t⟩⟩
    exact congrArg₂ (fun x y : F => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, F) F)) (L.toLink.periodic i t)
      (L.periodic_framing i t)

/-- **The vertical field frames the unit circle.** -/
theorem isNormalFraming_verticalUnknot :
    IsNormalFraming Knot.unknot fun i => field (Knot.unknot i) fun _ => Diagram.vertical :=
  (isNormalFraming_field_iff _ _).2 ⟨Diagram.verticalUnknot, rfl, rfl⟩

/-- The velocity frames no link with a component. -/
theorem not_isNormalFraming_velocity (K : Knot.Link 𝓘(ℝ, F) F (n + 1)) :
    ¬ IsNormalFraming K fun i => field (K i) (deriv (K i)) := fun h =>
  not_isNormalField_velocity (K 0) (h 0).2

/-- The zero field frames no link with a component. -/
theorem not_isNormalFraming_zero (K : Knot.Link 𝓘(ℝ, F) F (n + 1)) :
    ¬ IsNormalFraming K fun i => field (K i) 0 := fun h =>
  not_isNormalField_zero (K 0) (h 0).2

/-- A normal field that changes from one turn to the next frames no circle. -/
theorem not_isNormalFraming_exp :
    ¬ IsNormalFraming Knot.unknot fun i =>
      field (Knot.unknot i) fun t => Real.exp t • Diagram.vertical := fun h => by
  have h1 : Real.exp (0 + 2 * Real.pi) • Diagram.vertical = Real.exp 0 • Diagram.vertical :=
    congrArg (fun x : TangentBundle 𝓘(ℝ, Space) Space => (x.2 : Space)) ((h 0).1 0)
  have h2 := congrArg (fun v : Space => v 2) h1
  simp [Real.pi_ne_zero] at h2

end Space

/-! ### Framed links as sets of vectors -/

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  [IsManifold I ∞ M]

/-- The fields frame the link exactly when they are smooth, periodic fields along it that are
nowhere multiples of the velocity. -/
theorem isNormalFraming_iff (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M) :
    IsNormalFraming K ν ↔ (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (ν i)) ∧
      (∀ i, Function.Periodic (ν i) (2 * Real.pi)) ∧ (∀ i t, (ν i t).proj = K i t) ∧
      ∀ i t (c : ℝ), ν i t ≠ ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩ := by
  have hne : ∀ i t, (mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ) : E) ≠ 0 := fun i t h =>
    K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)
  constructor
  · refine fun h => ⟨fun i => (h i).2.1, fun i => (h i).1, fun i => (h i).2.2.1, fun i t c hc => ?_⟩
    refine (LinearIndependent.pair_iff' (hne i t)).1 ((h i).2.2.2 t) c ?_
    exact (congrArg (fun x : TangentBundle I M => (x.2 : E)) hc).symm
  · refine fun ⟨h1, h2, h3, h4⟩ i => ⟨h2 i, h1 i, h3 i, fun t => ?_⟩
    refine (LinearIndependent.pair_iff' (hne i t)).2 fun c hc => h4 i t c ?_
    have hp := h3 i t
    generalize ν i t = w at hc hp
    obtain ⟨x, v⟩ := w
    obtain rfl : x = K i t := hp
    exact congrArg (Bundle.TotalSpace.mk _) hc.symm

/-- **The vectors of a normal framing** are an oriented framed link in the sense of
`Lasagna.OrientedFramedLink`, and every such link comes from a normal framing. -/
theorem exists_orientedFramedLink :
    (∀ (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M), IsNormalFraming K ν →
      ∃ L : Lasagna.OrientedFramedLink I M, L.carrier = K.carrier ∧
        L.framing = {v | ∃ i t, v = ν i t}) ∧
      ∀ L : Lasagna.OrientedFramedLink I M, ∃ (n : ℕ) (K : Knot.Link I M n)
        (ν : Fin n → ℝ → TangentBundle I M), IsNormalFraming K ν ∧ L.carrier = K.carrier ∧
          L.framing = {v | ∃ i t, v = ν i t} := by
  have key : ∀ {m : ℕ} (K : Knot.Link I M m), Bundle.TotalSpace.proj '' {v : TangentBundle I M |
      ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩} = K.carrier := by
    intro m K
    ext x
    constructor
    · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  constructor
  · intro K ν h
    obtain ⟨h1, h2, h3, h4⟩ := (isNormalFraming_iff K ν).1 h
    exact ⟨⟨_, _, n, K, ν, h1, h2, h3, h4, rfl, rfl⟩, key K, rfl⟩
  · intro L
    obtain ⟨m, K, ν, h1, h2, h3, h4, h5, h6⟩ := L.exists_parametrization'
    refine ⟨m, K, ν, (isNormalFraming_iff K ν).2 ⟨h1, h2, h3, h4⟩, ?_, h6⟩
    rw [Lasagna.OrientedFramedLink.carrier, h5, key]

end Vectors

/-! ### Ribbons -/

section Ribbons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  [IsManifold I ∞ M]

/-- The constant field `(0, 1)` is normal along the line `θ ↦ (θ / 2π, 0)`. -/
theorem isNormalField_line :
    Export.IsNormalField 𝓘(ℝ, ℝ × ℝ) (fun θ : ℝ => (θ / (2 * Real.pi), (0 : ℝ)))
      (field (fun θ : ℝ => (θ / (2 * Real.pi), (0 : ℝ))) fun _ => (0, 1)) := by
  refine (isNormalField_field_iff _ _).2 ⟨(contDiff_id.div_const _).prodMk contDiff_const,
    contDiff_const, fun t => ?_⟩
  have h : HasDerivAt (fun θ : ℝ => (θ / (2 * Real.pi), (0 : ℝ))) (1 / (2 * Real.pi), 0) t :=
    ((hasDerivAt_id t).div_const _).prodMk (hasDerivAt_const t (0 : ℝ))
  rw [h.deriv, LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp [Real.pi_ne_zero] at h1 h2
  exact ⟨h1, h2⟩

omit [IsManifold I ∞ M] in
/-- An immersion of the plane carries the constant field `(0, 1)` along the line `θ ↦ (θ / 2π, 0)`
to a field that is independent of the velocity of the image of the line. -/
theorem linearIndependent_image {b : ℝ × ℝ → M} (hb : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I b) {θ : ℝ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (θ / (2 * Real.pi), 0))) :
    LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ) I (fun θ : ℝ => b (θ / (2 * Real.pi), 0)) θ (1 : ℝ) : E),
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (θ / (2 * Real.pi), 0) ((0 : ℝ), (1 : ℝ)) : E)] := by
  have hl := (isNormalField_field_iff _ _).1 isNormalField_line
  have h := mfderiv_comp θ (g := b) (hb _) (hl.1.contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have h1 : (mfderiv 𝓘(ℝ) I (fun θ : ℝ => b (θ / (2 * Real.pi), 0)) θ (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (θ / (2 * Real.pi), 0) : ℝ × ℝ →L[ℝ] E)
        (deriv (fun θ : ℝ => (θ / (2 * Real.pi), (0 : ℝ))) θ) :=
    congrArg (fun A : ℝ →L[ℝ] E => A 1) h
  rw [h1, LinearIndependent.pair_iff]
  intro a c hac
  refine LinearIndependent.pair_iff.1 (hl.2.2 θ) a c (hinj (Eq.trans ?_ (hac.trans ?_)))
  · exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) I b (θ / (2 * Real.pi), 0) : ℝ × ℝ →L[ℝ] E).map_add _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  · exact (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (θ / (2 * Real.pi), 0) : ℝ × ℝ →L[ℝ] E)).symm

/-- **A field with a ribbon is a normal framing** of the centre lines of the ribbon. -/
theorem exists_isNormalFraming {L : FramedLink I M} {ν : Fin n → ℝ → TangentBundle I M}
    (h : IsRibbonOf L ν) :
    ∃ K : Knot.Link I M n, IsNormalFraming K ν ∧ K.carrier ⊆ (L : Set M) := by
  obtain ⟨b, ⟨hsm, hper, himm, hinj, -⟩, hL, hν⟩ := h
  have := L.t2Space
  have hd : ∀ i, MDifferentiable 𝓘(ℝ, ℝ × ℝ) I (b i) := fun i => (hsm i).mdifferentiable (by simp)
  have hν' : ∀ i θ, ν i θ = tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(θ / (2 * Real.pi), 0), (0, 1)⟩ :=
    fun i θ => by
      rw [hν]
      congr 1
      field_simp
  have hs : ∀ θ : ℝ, (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := fun θ => by
    field_simp
  have hind : ∀ i θ, LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ) I (fun θ : ℝ => b i (θ / (2 * Real.pi), 0)) θ (1 : ℝ) : E),
        ((ν i θ).2 : E)] := fun i θ => by
    rw [hν']
    exact linearIndependent_image (hd i) (himm i _ 0 (by simp))
  refine ⟨{ toFun := fun i θ => b i (θ / (2 * Real.pi), 0)
            contMDiff' := fun i =>
              (hsm i).comp ((isNormalField_field_iff _ _).1 isNormalField_line).1.contMDiff
            periodic' := fun i θ => by simp only [hs, hper]
            mfderiv_ne_zero' := fun i θ h =>
              (hind i θ).ne_zero 0 (congrArg (fun A : ℝ →L[ℝ] E => A 1) h)
            injective' := fun i j s t h => ?_ }, fun i => ⟨fun θ => ?_, ?_, fun θ => ?_, hind i⟩, ?_⟩
  · obtain ⟨hij, -, k, hk⟩ := hinj i j _ 0 _ 0 (by simp) (by simp) h
    refine ⟨hij, -k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  · have h := tangentMap_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) (g := b i)
      (f := fun x : ℝ × ℝ => (x.1 + 1, x.2)) (hd i)
      ((differentiable_fst.add_const _).prodMk differentiable_snd).mdifferentiable
    rw [show (b i ∘ fun x : ℝ × ℝ => (x.1 + 1, x.2)) = b i from funext fun x => hper i x.1 x.2] at h
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1 + 1, x.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (θ / (2 * Real.pi), 0) := (hasFDerivAt_fst.add_const _).prodMk hasFDerivAt_snd
    have h2 : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ => (x.1 + 1, x.2))
        ⟨(θ / (2 * Real.pi), 0), (0, 1)⟩ = ⟨(θ / (2 * Real.pi) + 1, 0), (0, 1)⟩ := by
      rw [tangentMap, mfderiv_eq_fderiv, h1.fderiv]
      rfl
    rw [hν', hν', hs, ← h2]
    exact (congrFun h _).symm
  · have h := ((hsm i).contMDiff_tangentMap (m := ∞) (by simp)).comp isNormalField_line.1
    refine h.congr fun θ => (hν' i θ).trans rfl
  · rw [hν']
    rfl
  · rintro x hx
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 hx
    exact hL ▸ ⟨i, θ / (2 * Real.pi), 0, by simp, rfl⟩

/-- **Every framed link made of annuli is a ribbon** of a link framed by a normal field. -/
theorem exists_isRibbonOf (L : FramedLink I M) :
    ∃ (n : ℕ) (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M),
      IsNormalFraming K ν ∧ IsRibbonOf L ν := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have h : IsRibbonOf L fun i θ =>
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(θ / (2 * Real.pi), 0), (0, 1)⟩ := by
    refine ⟨b, hb, hL, fun i s => congrArg (fun r : ℝ => tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i)
      ⟨(r, 0), (0, 1)⟩) (mul_div_cancel_left₀ s Real.two_pi_pos.ne').symm⟩
  obtain ⟨K, hK, -⟩ := exists_isNormalFraming h
  exact ⟨n, K, _, hK, h⟩

end Ribbons

/-! ### Ribbons in normed spaces -/

/-- **The narrow bands** of half-width `w` along a framed link of a normed space are a ribbon of
it, the vectors of the field being multiplied by `w`. -/
theorem isRibbonOf_bandLink {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Knot.FramedLink F n) (w : ℝ) (h : IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w)) :
    IsRibbonOf (L.bandLink w h) fun i => field (L.toFun i) fun t => w • L.framing i t := by
  refine ⟨L.bandOfWidth w, h, rfl, fun i s => ?_⟩
  have h1 : fderiv ℝ (L.bandOfWidth w i) (s, 0) (0, 1) = w • L.framing i (2 * Real.pi * s) := by
    rw [L.bandOfWidth_eq_curveBand, (hasFDerivAt_curveBand (fun i => L.toLink.contDiff i)
      (fun i => L.contDiff_framing i) w i (s, 0)).fderiv]
    simp [bandScale_apply, NormalBand.bandDeriv_apply]
  rw [tangentMap, mfderiv_eq_fderiv]
  exact congrArg₂ (fun x y : F => (⟨x, y⟩ : TangentBundle 𝓘(ℝ, F) F))
    (L.bandOfWidth_zero_right w i s) h1

/-- **The cylinder over the unit circle** between the heights `-1` and `1` is a ribbon of the
circle with the vertical field. -/
theorem isRibbonOf_cylinder {L : FramedLink 𝓘(ℝ, Space) Space}
    (hL : (L : Set Space) = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1}) :
    IsRibbonOf L fun i : Fin 1 => field (Knot.unknot i) fun _ => Diagram.vertical := by
  have h := isRibbonOf_bandLink Diagram.verticalUnknot 1
    (Diagram.isBandFamily_verticalUnknot one_pos)
  rw [FramedLink.ext (L := L) (hL.trans (Diagram.bandSet_verticalUnknot one_pos).symm :
    _ = (Diagram.verticalUnknot.bandLink 1 (Diagram.isBandFamily_verticalUnknot one_pos) : Set _))]
  simp only [one_smul] at h
  exact h

/-- **The cylinder is no ribbon of the inward normals** of the circle, which are not tangent to
it. -/
theorem not_isRibbonOf_cylinder {L : FramedLink 𝓘(ℝ, Space) Space}
    (hL : (L : Set Space) = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1}) :
    ¬ IsRibbonOf L fun i : Fin 1 => field (Knot.unknot i) fun t => -Knot.unknot i t := by
  rintro ⟨b, hb, hb', hν⟩
  have h0 : b 0 (0, 0) = Knot.unknot 0 (2 * Real.pi * 0) :=
    congrArg Bundle.TotalSpace.proj (hν 0 0)
  have h1 : fderiv ℝ (b 0) (0, 0) (0, 1) = -Knot.unknot 0 (2 * Real.pi * 0) := by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun x : TangentBundle 𝓘(ℝ, Space) Space => (x.2 : Space)) (hν 0 0)
  have hu : Knot.unknot 0 (2 * Real.pi * 0) = !₂[1, 0, 0] := by
    change !₂[Real.cos (2 * Real.pi * 0), Real.sin (2 * Real.pi * 0), 0] = _
    simp
  rw [hu] at h0 h1
  have h2 : HasDerivAt (fun t : ℝ => b 0 (0, t)) (fderiv ℝ (b 0) (0, 0) (0, 1)) 0 :=
    (((contMDiff_iff_contDiff.1 (hb.1 0)).differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := ((0 : ℝ), (0 : ℝ)))).comp_hasDerivAt 0 ((hasDerivAt_const 0 (0 : ℝ)).prodMk
        (hasDerivAt_id 0))
  have h3 := fun k : Fin 3 =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := ((h3 0).pow 2).add ((h3 1).pow 2)
  have h5 : (fun t : ℝ => b 0 (0, t) 0 ^ 2 + b 0 (0, t) 1 ^ 2) =ᶠ[nhds 0] fun _ => 1 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    have h : b 0 (0, t) ∈ (L : Set Space) := hb' ▸ ⟨0, 0, t, abs_le.2 ht, rfl⟩
    rw [hL] at h
    exact h.1
  have h6 := h4.unique ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq h5)
  simp [h1, h0] at h6

end

end Published2.FramedLinks.NormalFramingSanity
