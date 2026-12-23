import Canon.Topology.ThreeManifold.HeegaardSplitting.LensSpace
import Canon.Topology.MappingClassGroup.CentralExtension

noncomputable section

open scoped MatrixGroups

namespace GenusOneHeegaard

/-- The matrix `[[3, 5], [1, 2]]` sends the point `(1/2, 1/3)` of `(ℝ/ℤ)²` to
`(3/2 + 5/3, 1/2 + 2/3) = (19/6, 7/6) = (1/6, 1/6)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusMap_value :
    torusMap !![3, 5; 1, 2] (((1 / 2 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)) =
      (((1 / 6 : ℝ) : UnitAddCircle), ((1 / 6 : ℝ) : UnitAddCircle)) := by
  simp only [torusMap, ContinuousMap.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add,
    ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
  refine Prod.ext ?_ ?_ <;> simp only <;> rw [QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff]
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩

/-- `S = [[0, -1], [1, 0]]` acts on the torus as the standing `S(x, y) = (-y, x)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusHomeo_S : torusHomeo ModularGroup.S = Homeomorph.torusS := by
  ext x <;> simp [torusHomeo, torusMap, Homeomorph.torusS, ModularGroup.coe_S]

/-- `T = [[1, 1], [0, 1]]` acts on the torus as the standing `T(x, y) = (x + y, y)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusHomeo_T : torusHomeo ModularGroup.T = Homeomorph.torusT := by
  ext x <;> simp [torusHomeo, torusMap, Homeomorph.torusT, ModularGroup.coe_T]

/-- The mapping classes compose as the matrices multiply: `(ΓΔ)x = Γ(Δx)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusHomeo_mul (Γ Δ : SL(2, ℤ)) (x : UnitAddCircle × UnitAddCircle) :
    torusHomeo (Γ * Δ) x = torusHomeo Γ (torusHomeo Δ x) :=
  torusMap_mul _ _ x

/-- `SendsBTo Γ p q` reads off the second column of `Γ`: `Γ₀₁ = p`, `Γ₁₁ = q`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem sendsBTo_iff (Γ : SL(2, ℤ)) (p q : ℤ) : SendsBTo Γ p q ↔ Γ 0 1 = p ∧ Γ 1 1 = q := by
  simp only [SendsBTo, funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  simp

/-- The print's clause as a curve: if `Γ` maps `b` to `a^p b^q`, the loop `t ↦ (0, t)` (the cycle
`b`) goes to `t ↦ (p t, q t)`, the curve of class `p a + q b`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusHomeo_b {Γ : SL(2, ℤ)} {p q : ℤ} (h : SendsBTo Γ p q) (t : UnitAddCircle) :
    torusHomeo Γ (0, t) = (p • t, q • t) := by
  obtain ⟨hp, hq⟩ := (sendsBTo_iff Γ p q).1 h
  simp [torusHomeo, torusMap, hp, hq]

/-- A mapping class sending `b` to `a^p b^q` exists exactly for coprime `p`, `q`: the second
column of a matrix of determinant one is coprime, and Bézout gives the first.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem exists_sendsBTo_iff (p q : ℤ) : (∃ Γ : SL(2, ℤ), SendsBTo Γ p q) ↔ IsCoprime p q := by
  constructor
  · rintro ⟨Γ, h⟩
    obtain ⟨hp, hq⟩ := (sendsBTo_iff Γ p q).1 h
    have hd := Γ.det_coe
    rw [Matrix.det_fin_two, hp, hq] at hd
    exact ⟨-Γ 1 0, Γ 0 0, by linarith⟩
  · rintro ⟨u, v, huv⟩
    refine ⟨⟨!![v, p; -u, q], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linarith
    · exact (sendsBTo_iff _ p q).2 ⟨rfl, rfl⟩

/-- Non-example: no `Γ ∈ SL(2, ℤ)` maps `b` to `a^2 b^4`, so the print gives no `L_{2,4}`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem not_exists_sendsBTo_two_four : ¬ ∃ Γ : SL(2, ℤ), SendsBTo Γ 2 4 := by
  rw [exists_sendsBTo_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- `[[3, 5], [1, 2]]` maps `b` to `a^5 b^2`: a gluing for `L_{5,2}`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem sendsBTo_five_two :
    SendsBTo ⟨!![3, 5; 1, 2], by rw [Matrix.det_fin_two_of]; norm_num⟩ 5 2 :=
  (sendsBTo_iff _ 5 2).2 ⟨rfl, rfl⟩

/-- `S` maps `b` to `a^{-1}`: a gluing of `L_{-1,0}`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem sendsBTo_S : SendsBTo ModularGroup.S (-1) 0 := by
  rw [sendsBTo_iff]
  simp [ModularGroup.coe_S]

/-- The boundary torus lies on the boundary `‖z‖ = 1` of the disc factor.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem norm_boundaryInclusion (x : UnitAddCircle × UnitAddCircle) :
    ‖((boundaryInclusion x).1 : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The cycle `b` lies in the slice `D² × {0}`: it is the meridian, bounding a disc.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem boundaryInclusion_b (t : UnitAddCircle) : (boundaryInclusion (0, t)).2 = 0 := rfl

/-- The cycle `a` runs along `{1} × S¹`, parallel to the core: the generator of `π₁(D² × S¹)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem boundaryInclusion_a (t : UnitAddCircle) :
    ((boundaryInclusion (t, 0)).1 : ℂ) = 1 ∧ (boundaryInclusion (t, 0)).2 = t := by
  refine ⟨?_, rfl⟩
  simp [boundaryInclusion, AddCircle.toCircle_zero]

/-- The boundary torus is embedded injectively: distinct points of `T²` stay distinct.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem boundaryInclusion_injective : Function.Injective boundaryInclusion := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [boundaryInclusion, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective h₁), h₂]

/-- The solid torus is compact (the disc is closed).
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem compactSpace_solidTorus : CompactSpace SolidTorus := inferInstance

/-- In the gluing by `S` the meridian point `ι(0, t)` of the first solid torus is the point
`ι(-t, 0)` of the second, on its longitude.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem lensSpace_S_meridian (t : UnitAddCircle) :
    (Quot.mk _ (.inl (boundaryInclusion (0, t))) : LensSpace (-1) 0 _ sendsBTo_S) =
      Quot.mk _ (.inr (boundaryInclusion (-t, 0))) := by
  apply Quot.sound
  refine ⟨(0, t), rfl, ?_⟩
  rw [torusHomeo_S]
  simp [Homeomorph.torusS]

/-- In the first solid torus the gluing touches only boundary points: two points of the first
solid torus, one of them interior (`‖z‖ < 1`), are identified in the glued space only if they
are equal.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem heegaardGluing_interior_eq (Γ : SL(2, ℤ)) {v w : SolidTorus} (hv : ‖(v.1 : ℂ)‖ < 1)
    (h : (Quot.mk _ (.inl v) : HeegaardGluing Γ) = Quot.mk _ (.inl w)) : v = w := by
  let f : SolidTorus ⊕ SolidTorus → Option SolidTorus := fun u =>
    Sum.elim (fun v => if ‖(v.1 : ℂ)‖ < 1 then some v else none) (fun _ => none) u
  have hf : ∀ a b, GlueRel Γ a b → f a = f b := by
    rintro _ _ ⟨x, rfl, rfl⟩
    simp [f, norm_boundaryInclusion]
  have := congrArg (Quot.lift f hf) h
  simp only [f, Sum.elim_inl, hv, if_true] at this
  split_ifs at this with hw
  exact Option.some_injective _ this

/-- The lens space is compact: a quotient of two compact solid tori.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem compactSpace_lensSpace (p q : ℤ) (Γ : SL(2, ℤ)) (h : SendsBTo Γ p q) :
    CompactSpace (LensSpace p q Γ h) :=
  Quot.compactSpace

/-- The `k`-fold twist of the solid torus along its meridian disc,
`(z, y) ↦ (e^{2πi k y} z, y)`. On the boundary it is `[[1, 0], [k, 1]]`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def diskTwist (k : ℤ) : C(SolidTorus, SolidTorus) where
  toFun v := (⟨((k • v.2).toCircle : ℂ) * (v.1 : ℂ), by
    have h := v.1.2
    rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
    rwa [norm_mul, Circle.norm_coe, one_mul]⟩, v.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    refine Continuous.mul ?_ (continuous_subtype_val.comp continuous_fst)
    exact continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_snd.zsmul k))

/-- The twists of the solid torus compose by adding their numbers of turns.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem diskTwist_diskTwist (k l : ℤ) (v : SolidTorus) :
    diskTwist k (diskTwist l v) = diskTwist (k + l) v := by
  simp [diskTwist, add_smul, AddCircle.toCircle_add, mul_assoc]

/-- The twist with no turn is the identity.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem diskTwist_zero (v : SolidTorus) : diskTwist 0 v = v := by
  simp [diskTwist, AddCircle.toCircle_zero]

/-- On the boundary torus the twist is the mapping class `[[1, 0], [k, 1]]`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem diskTwist_boundaryInclusion (k : ℤ) (x : UnitAddCircle × UnitAddCircle) :
    diskTwist k (boundaryInclusion x) = boundaryInclusion (x.1, k • x.1 + x.2) := by
  simp [diskTwist, boundaryInclusion, AddCircle.toCircle_add]

/-- Two mapping classes with the same image of `b` differ by a power of the twist
`[[1, 0], [k, 1]]`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem exists_twist_of_sendsBTo {Γ Δ : SL(2, ℤ)} {p q : ℤ} (h : SendsBTo Γ p q)
    (h' : SendsBTo Δ p q) : ∃ k : ℤ, (Δ : Matrix (Fin 2) (Fin 2) ℤ) =
      (Γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; k, 1] := by
  obtain ⟨hp, hq⟩ := (sendsBTo_iff Γ p q).1 h
  obtain ⟨hp', hq'⟩ := (sendsBTo_iff Δ p q).1 h'
  have hΓ := Γ.det_coe
  have hΔ := Δ.det_coe
  rw [Matrix.det_fin_two, hp, hq] at hΓ
  rw [Matrix.det_fin_two, hp', hq'] at hΔ
  refine ⟨Γ 0 0 * Δ 1 0 - Γ 1 0 * Δ 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq, hp', hq']
  · linear_combination (Γ 0 0) * hΔ - (Δ 0 0) * hΓ
  · linear_combination (Γ 1 0) * hΔ - (Δ 1 0) * hΓ

/-- The twist of the first solid torus carries the gluing by `Γ [[1, 0], [k, 1]]` to the gluing
by `Γ`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def twistMap {Γ Δ : SL(2, ℤ)} (k : ℤ)
    (h : (Δ : Matrix (Fin 2) (Fin 2) ℤ) =
      (Γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; k, 1]) :
    C(HeegaardGluing Δ, HeegaardGluing Γ) where
  toFun := Quot.lift
    (Sum.elim (fun v => Quot.mk _ (.inl (diskTwist k v))) (fun v => Quot.mk _ (.inr v))) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      show Quot.mk (GlueRel Γ) _ = Quot.mk (GlueRel Γ) _
      rw [diskTwist_boundaryInclusion]
      refine Quot.sound ⟨(x.1, k • x.1 + x.2), rfl, ?_⟩
      have hx : torusMap !![1, 0; k, 1] x = (x.1, k • x.1 + x.2) := by simp [torusMap]
      have : torusHomeo Δ x = torusHomeo Γ (x.1, k • x.1 + x.2) := by
        show torusMap Δ x = torusMap Γ _
        rw [h, torusMap_mul, hx]
      rw [this])
  continuous_toFun := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
    · exact continuous_quot_mk.comp (continuous_inl.comp (diskTwist k).continuous)
    · exact continuous_quot_mk.comp continuous_inr

/-- The image of the meridian fixes the space: gluings by two mapping classes that send `b` to
`a^p b^q` are homeomorphic. With `b` the core this fails.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem lensSpace_indep (p q : ℤ) {Γ Δ : SL(2, ℤ)} (h : SendsBTo Γ p q) (h' : SendsBTo Δ p q) :
    Nonempty (LensSpace p q Γ h ≃ₜ LensSpace p q Δ h') := by
  obtain ⟨k, hk⟩ := exists_twist_of_sendsBTo h h'
  have hk' : (Γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (Δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -k, 1] := by
    rw [hk, Matrix.mul_assoc]
    simp [Matrix.one_fin_two.symm]
  refine ⟨{ toFun := twistMap (-k) hk', invFun := twistMap k hk,
            left_inv := ?_, right_inv := ?_,
            continuous_toFun := (twistMap (-k) hk').continuous,
            continuous_invFun := (twistMap k hk).continuous }⟩
  · rintro ⟨v | v⟩
    · show Quot.mk (GlueRel Γ) (.inl (diskTwist k (diskTwist (-k) v))) = _
      rw [diskTwist_diskTwist, add_neg_cancel, diskTwist_zero]
    · rfl
  · rintro ⟨v | v⟩
    · show Quot.mk (GlueRel Δ) (.inl (diskTwist (-k) (diskTwist k v))) = _
      rw [diskTwist_diskTwist, neg_add_cancel, diskTwist_zero]
    · rfl

/-- The gluing by the identity, `L_{0,1}`, has a map onto the circle that is the core coordinate
on both solid tori, as `S² × S¹` has.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem exists_coreMap_lensSpace_zero_one (h : SendsBTo 1 0 1) :
    ∃ f : C(LensSpace 0 1 1 h, UnitAddCircle),
      ∀ v : SolidTorus, f (Quot.mk _ (.inl v)) = v.2 ∧ f (Quot.mk _ (.inr v)) = v.2 := by
  refine ⟨⟨Quot.lift (Sum.elim Prod.snd Prod.snd) ?_, ?_⟩, fun v => ⟨rfl, rfl⟩⟩
  · rintro _ _ ⟨x, rfl, rfl⟩
    simp [torusHomeo, torusMap, boundaryInclusion]
  · exact continuous_quot_lift _ (Continuous.sumElim continuous_snd continuous_snd)

end GenusOneHeegaard

end
