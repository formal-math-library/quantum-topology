import Canon.Published2.MappingClass.PeriodicCurve
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Topology.TorusAnosov
import Canon.Surface.CurveGraph.Sanity
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Tests for mapping classes with a periodic curve

* The condition is read on any representative, and as a vertex of the curve graph that a positive
  power fixes; it passes to conjugates, inverses, powers and roots.
* Reducible classes have a periodic curve, and so do classes of finite order on a surface with an
  essential curve.
* On the torus the class of a matrix `A` has one exactly when `|tr A| ≤ 2`, which is when it is not
  pseudo-Anosov; the quarter turn has one, though it keeps no essential curve itself.
* Without marked points, or with one, no class of the plane has a periodic curve; with four marked
  points the identity has one.
-/

namespace Published2.MappingClass.PeriodicCurveSanity

open scoped Manifold ContDiff
open Set Surface Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- A diffeomorphism fixing the boundary and keeping the marked points, on the interior off the
marked points. -/
def offMarked (f : diffeoGroup o P) : ↥(I.interior S \ P) ≃ₜ ↥(I.interior S \ P) :=
  (f : S ≃ₜ S).subtype fun x => by
    have h := image_interior_diff_of_mem_diffeoGroup f.2
    exact ⟨fun hx => h ▸ mem_image_of_mem _ hx, fun hx => by
      obtain ⟨y, hy, hyx⟩ := h.symm ▸ hx
      exact (f : S ≃ₜ S).injective hyx ▸ hy⟩

theorem offMarked_mul (f g : diffeoGroup o P) : offMarked (f * g) = offMarked f * offMarked g :=
  rfl

theorem offMarked_pow (f : diffeoGroup o P) (k : ℕ) : offMarked (f ^ k) = offMarked f ^ k := by
  induction k with
  | zero => ext x; rfl
  | succ k ih =>
    ext x
    rw [pow_succ, pow_succ, ← ih]
    rfl

/-- The image of a curve, read off the marked points. -/
theorem preimage_image_coe (f : diffeoGroup o P) (c : Set ↥(I.interior S \ P)) :
    Subtype.val ⁻¹' ((f : S ≃ₜ S) '' (Subtype.val '' c)) = offMarked f '' c := by
  have h : (f : S ≃ₜ S) '' (Subtype.val '' c) = Subtype.val '' (offMarked f '' c) := by
    rw [← image_comp, ← image_comp]
    rfl
  rw [h, preimage_image_eq _ Subtype.val_injective]

/-- Isotopic diffeomorphisms carry a curve to isotopic curves. -/
theorem isotopicB_of_mk_eq {f g : diffeoGroup o P}
    (h : (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g) (c : Set ↥(I.interior S \ P)) :
    IsotopicB (offMarked f '' c) (offMarked g '' c) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Mod.mk_eq_mk_iff.1 h
  have hc : Continuous fun p : ℝ × S => F p.1 p.2 := hs.continuous
  let G : ℝ → diffeoGroup o P := fun t => ⟨F t, hF t⟩
  have hG0 : G 0 = f := Subtype.ext h0
  have hG1 : G 1 = g := Subtype.ext h1
  refine ⟨fun p => offMarked (G p.1) ((offMarked f).symm p.2.1), ?_, fun t => ?_, fun x => ?_, ?_⟩
  · refine Continuous.subtype_mk (hc.comp (Continuous.prodMk ?_ ?_)) _ <;> fun_prop
  · exact (offMarked (G t)).isEmbedding.comp
      ((offMarked f).symm.isEmbedding.comp IsEmbedding.subtypeVal)
  · simp [hG0]
  · ext y
    constructor
    · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [hG1]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨offMarked f x, x, hx, rfl⟩, by simp [hG1]⟩

/-- Whether a mapping class has a periodic curve is read on any representative `f`: some positive
power of `f` carries an essential curve to an isotopic one. -/
theorem hasPeriodicCurve_mk_iff (f : diffeoGroup o P) :
    HasPeriodicCurve (QuotientGroup.mk f : Mod o P) ↔
      ∃ c : Set ↥(I.interior S \ P), IsEssentialCurve c ∧
        ∃ k : ℕ, 0 < k ∧ IsotopicB ((offMarked f ^ k) '' c) c := by
  constructor
  · rintro ⟨c, k, g, hc, hk, hg, h⟩
    refine ⟨c, hc, k, hk, ?_⟩
    rw [preimage_image_coe] at h
    rw [← offMarked_pow]
    exact (isotopicB_of_mk_eq (by rw [QuotientGroup.mk_pow, hg]) c).trans h
  · rintro ⟨c, hc, k, hk, h⟩
    refine ⟨c, k, f ^ k, hc, hk, QuotientGroup.mk_pow _ f k, ?_⟩
    rwa [preimage_image_coe, offMarked_pow]

/-- A mapping class has a periodic curve exactly when some positive power of it fixes a vertex of
the curve graph of the surface without its boundary and its marked points. -/
theorem hasPeriodicCurve_mk_iff_exists_vertex (f : diffeoGroup o P) :
    HasPeriodicCurve (QuotientGroup.mk f : Mod o P) ↔
      ∃ (a : EssentialCurveClass ↥(I.interior S \ P)) (k : ℕ), 0 < k ∧
        (curveGraphMap ↥(I.interior S \ P) (offMarked f) ^ k) a = a := by
  rw [hasPeriodicCurve_mk_iff]
  constructor
  · rintro ⟨c, hc, k, hk, h⟩
    refine ⟨EssentialCurveClass.mk c hc, k, hk, ?_⟩
    rw [← map_pow]
    exact (CurveGraphSanity.curveGraphMap_mk_eq_self_iff _ hc).2 h
  · rintro ⟨a, k, hk, h⟩
    obtain ⟨c, hc, rfl⟩ := a.exists_mk
    rw [← map_pow] at h
    exact ⟨c, hc, k, hk, (CurveGraphSanity.curveGraphMap_mk_eq_self_iff _ hc).1 h⟩

/-- A positive power of a mapping class has a periodic curve exactly when the class has one. -/
theorem hasPeriodicCurve_pow_iff (φ : Mod o P) {m : ℕ} (hm : 0 < m) :
    HasPeriodicCurve (φ ^ m) ↔ HasPeriodicCurve φ := by
  constructor
  · rintro ⟨c, k, f, hc, hk, hf, h⟩
    exact ⟨c, m * k, f, hc, Nat.mul_pos hm hk, by rw [hf, pow_mul], h⟩
  · intro h
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨a, k, hk, ha⟩ := (hasPeriodicCurve_mk_iff_exists_vertex f).1 h
    rw [← QuotientGroup.mk_pow, hasPeriodicCurve_mk_iff_exists_vertex]
    refine ⟨a, k, hk, ?_⟩
    rw [offMarked_pow, map_pow, ← pow_mul, mul_comm, pow_mul]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, RelIso.mul_apply, ha, ih]

/-- Conjugate mapping classes have periodic curves together. -/
theorem hasPeriodicCurve_conj (φ ψ : Mod o P) (h : HasPeriodicCurve φ) :
    HasPeriodicCurve (ψ * φ * ψ⁻¹) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨a, k, hk, ha⟩ := (hasPeriodicCurve_mk_iff_exists_vertex f).1 h
  refine (hasPeriodicCurve_mk_iff_exists_vertex (g * f * g⁻¹)).2
    ⟨curveGraphMap _ (offMarked g) a, k, hk, ?_⟩
  have e : offMarked (g * f * g⁻¹) = offMarked g * offMarked f * (offMarked g)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, conj_pow, RelIso.mul_apply, RelIso.mul_apply,
    RelIso.inv_apply_self, ha]

/-- A mapping class has a periodic curve when its inverse has one. -/
theorem hasPeriodicCurve_inv (φ : Mod o P) (h : HasPeriodicCurve φ) : HasPeriodicCurve φ⁻¹ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨a, k, hk, ha⟩ := (hasPeriodicCurve_mk_iff_exists_vertex f).1 h
  refine (hasPeriodicCurve_mk_iff_exists_vertex f⁻¹).2 ⟨a, k, hk, ?_⟩
  have e : offMarked f⁻¹ = (offMarked f)⁻¹ := rfl
  rw [e, map_inv, inv_pow]
  conv_lhs => rw [← ha]
  exact RelIso.inv_apply_self _ a

/-- A mapping class of finite order has a periodic curve as soon as the surface has an essential
curve. -/
theorem hasPeriodicCurve_of_isOfFinOrder {φ : Mod o P} (hφ : IsOfFinOrder φ)
    {c : Set ↥(I.interior S \ P)} (hc : IsEssentialCurve c) : HasPeriodicCurve φ := by
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hφ
  refine ⟨c, k, 1, hc, hk, by rw [h, QuotientGroup.mk_one], ?_⟩
  rw [preimage_image_coe]
  exact (image_id c).symm ▸ IsotopicB.refl c

/-- A reducible mapping class has a periodic curve: it permutes the curves of a system. -/
theorem hasPeriodicCurve_of_isReducible [T2Space S] {φ : Mod o P} (h : Mod.IsReducible φ) :
    HasPeriodicCurve φ := by
  obtain ⟨f, rfl, C, ⟨n, c, hc, hd, rfl, hne⟩, hfC⟩ := h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  have hcirc : ∀ i, IsCompact (c i) ∧ IsConnected (c i) := fun i => by
    obtain ⟨γ, hγ, hr⟩ := (hc i).1
    exact hr ▸ ⟨isCompact_range hγ.continuous, isConnected_range hγ.continuous⟩
  have hU : offMarked f '' (⋃ i, c i) = ⋃ i, c i := by
    refine Subtype.val_injective.image_injective ?_
    rw [← image_iUnion] at hfC
    rw [← preimage_image_coe, hfC, preimage_image_eq _ Subtype.val_injective]
  obtain ⟨m, hm, hcm⟩ := Homeomorph.exists_pow_image_eq (fun i => (hcirc i).1)
    (fun i => (hcirc i).2) hd (offMarked f) hU i
  exact (hasPeriodicCurve_mk_iff f).2 ⟨c i, ⟨(hc i).1, fun h => (hc i).2.1 h.isContractibleCurve,
    (hc i).2.2⟩, m, hm, hcm.symm ▸ IsotopicB.refl _⟩

end General

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The torus, as its own interior without marked points. -/
noncomputable def torusHomeo : ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))) ≃ₜ
    Circle × Circle :=
  (Homeomorph.setCongr EssentialCurve.torus_interior_diff_empty).trans (Homeomorph.Set.univ _)

/-- A homeomorphism of the torus that carries a simple closed curve to an isotopic one preserves
its homology class up to sign. -/
theorem mulVec_loopClass_of_isotopicB {G : Circle × Circle ≃ₜ Circle × Circle}
    {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hG : (G : C(Circle × Circle, Circle × Circle)).Homotopic (Torus.monomialMap B))
    {γ : C(Circle, Circle × Circle)} (hγ : IsEmbedding γ)
    (h : IsotopicB (G '' range γ) (range γ)) :
    B.mulVec (Torus.loopClass γ) = Torus.loopClass γ ∨
      B.mulVec (Torus.loopClass γ) = -Torus.loopClass γ := by
  obtain ⟨F, hFc, hFe, hF0, hF1⟩ := h
  let κ : C(Circle, ↥(G '' range γ)) :=
    ⟨fun z => ⟨G (γ z), mem_image_of_mem G (mem_range_self z)⟩, by fun_prop⟩
  let δ : C(Circle, Circle × Circle) := ⟨fun z => F (1, κ z), by fun_prop⟩
  have hδ : IsEmbedding δ := (δ.continuous.isClosedEmbedding ((hFe 1).injective.comp
    fun z w hzw => hγ.injective (G.injective (congrArg Subtype.val hzw)))).isEmbedding
  have hr : range γ = range δ := by
    rw [← hF1]
    refine subset_antisymm ?_ (range_subset_iff.2 fun z => mem_range_self (κ z))
    rintro _ ⟨⟨_, _, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hγ hδ hr
  have h1 : ((G : C(Circle × Circle, Circle × Circle)).comp γ).Homotopic δ :=
    ⟨{ toFun := fun q => F (q.1, κ q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => hF0 (κ z)
       map_one_left := fun z => rfl }⟩
  have h2 : δ = γ.comp (s : C(Circle, Circle)) := ContinuousMap.ext hs
  rw [← Torus.loopClass_comp_of_homotopic hG γ, Torus.loopClass_eq_of_homotopic h1, h2]
  exact Torus.loopClass_comp_homeomorph γ s

/-- The meridian of the torus is an essential curve. -/
theorem exists_isEssentialCurve_torus : ∃ c : Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \
    (∅ : Set (Circle × Circle))), IsEssentialCurve c :=
  ⟨_, CurveGraphSanity.isEssentialCurve_meridian.image torusHomeo.symm⟩

/-- The class of a hyperbolic matrix has no periodic curve: a power that kept a curve would keep
its homology class up to sign. -/
theorem not_hasPeriodicCurve_modHom (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : 2 < |A.1.trace|) : ¬ HasPeriodicCurve (Torus.modHom o A) := by
  rw [Torus.modHom_apply, hasPeriodicCurve_mk_iff]
  rintro ⟨c, hc, k, hk, h⟩
  have hC := hc.image torusHomeo
  obtain ⟨γ, hγ, hr⟩ := hC.1
  let γ' : C(Circle, Circle × Circle) := ⟨γ, hγ.continuous⟩
  let G : Circle × Circle ≃ₜ Circle × Circle := (Torus.slDiffeo o A ^ k : diffeoGroup o _)
  have himg : torusHomeo '' ((offMarked (Torus.slDiffeo o A) ^ k) '' c) =
      G '' (torusHomeo '' c) := by
    rw [← offMarked_pow, ← image_comp, ← image_comp]
    rfl
  have h' := h.image torusHomeo
  rw [himg, ← hr] at h'
  have hG : (G : C(Circle × Circle, Circle × Circle)).Homotopic
      (Torus.monomialMap (A.1 ^ k)) := Torus.homotopic_pow (.refl _) k
  have h0 := Matrix.eq_zero_of_pow_mulVec_eq A.1 A.det_coe hA hk
    (mulVec_loopClass_of_isotopicB (γ := γ') hG hγ h')
  exact hC.2.1 (IsContractibleCurve.boundsDisk_torus
    ⟨γ', hγ, hr, Torus.loopClass_eq_zero_iff.1 h0⟩)

/-- Value: on the torus the class of a matrix `A` of determinant one has a periodic curve exactly
when `|tr A| ≤ 2`. -/
theorem hasPeriodicCurve_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    HasPeriodicCurve (Torus.modHom o A) ↔ |A.1.trace| ≤ 2 := by
  refine ⟨fun h => not_lt.1 fun hA => not_hasPeriodicCurve_modHom o A hA h, fun hA => ?_⟩
  rcases hA.lt_or_eq with h | h
  · obtain ⟨c, hc⟩ := exists_isEssentialCurve_torus
    exact hasPeriodicCurve_of_isOfFinOrder
      (Mod.isPeriodic_iff_isOfFinOrder.1 (Torus.isPeriodic_modHom_of_abs_trace_lt_two o A h)) hc
  · exact hasPeriodicCurve_of_isReducible (Torus.isReducible_modHom_of_abs_trace_eq_two o A h)

/-- The power is needed: the quarter turn of the torus has a periodic curve, as its square reverses
every linear curve, but it carries no essential curve to an isotopic one. -/
theorem hasPeriodicCurve_quarterTurn : HasPeriodicCurve (Torus.modHom o Torus.quarterTurnMatrix) ∧
    ∀ C : Set (Circle × Circle), IsEssentialCurve C →
      ¬ IsotopicB ((Torus.slDiffeo o Torus.quarterTurnMatrix : Circle × Circle ≃ₜ Circle × Circle) ''
        C) C := by
  refine ⟨(hasPeriodicCurve_modHom_iff o _).2 (by rw [Torus.trace_quarterTurnMatrix]; norm_num),
    fun C hC h => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := hC.1
  let γ' : C(Circle, Circle × Circle) := ⟨γ, hγ.continuous⟩
  have h1 := mulVec_loopClass_of_isotopicB (γ := γ') (B := Torus.quarterTurnMatrix.1) (.refl _) hγ h
  refine hC.2.1 (IsContractibleCurve.boundsDisk_torus
    ⟨γ', hγ, rfl, Torus.loopClass_eq_zero_iff.1 ?_⟩)
  have h0 := h1.imp (fun h => And.intro (congrFun h 0) (congrFun h 1))
    fun h => And.intro (congrFun h 0) (congrFun h 1)
  simp only [Torus.quarterTurnMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] at h0
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> omega

/-- Value: the linear classes of the torus without a periodic curve are the pseudo-Anosov ones. -/
theorem isPseudoAnosov_modHom_iff_not_hasPeriodicCurve (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Mod.IsPseudoAnosov (Torus.modHom o A) ↔ ¬ HasPeriodicCurve (Torus.modHom o A) := by
  rw [Torus.isPseudoAnosov_modHom_iff, hasPeriodicCurve_modHom_iff, not_le]

end Torus

section Plane

/-- In the plane with the origin marked no mapping class has a periodic curve, although the
identity keeps the unit circle: that circle goes once around the marked point. -/
theorem not_hasPeriodicCurve_markedPlane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (φ : Mod o ({0} : Set ℂ)) : ¬ HasPeriodicCurve φ := by
  rintro ⟨c, -, -, hc, -⟩
  have h := hc.image (Homeomorph.setCongr (t := {z : ℂ | z ≠ 0})
    (EssentialCurve.plane_interior_diff_zero.trans rfl))
  exact CurveGraphSanity.isEmpty_essentialCurveClass_puncturedPlane.false
    (EssentialCurveClass.mk _ h)

/-- In the plane without marked points no mapping class has a periodic curve, every simple closed
curve bounding a disc. -/
theorem not_hasPeriodicCurve_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (φ : Mod o (∅ : Set ℂ)) : ¬ HasPeriodicCurve φ := by
  rintro ⟨c, -, -, hc, -⟩
  have h := hc.image ((Homeomorph.setCongr EssentialCurve.plane_interior_diff_empty).trans
    (Homeomorph.Set.univ ℂ))
  exact h.2.1 h.1.boundsDisk_complex

/-- With the four points `±1`, `±3` of the plane marked, the identity has a periodic curve, a circle
around `1` and `3`. -/
theorem hasPeriodicCurve_four_marked (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    HasPeriodicCurve (1 : Mod o ({-3, -1, 1, 3} : Set ℂ)) := by
  have e : (({-3, -1, 1, 3} : Set ℂ)ᶜ) = 𝓘(ℝ, ℂ).interior ℂ \ {-3, -1, 1, 3} := by
    rw [ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  exact hasPeriodicCurve_of_isOfFinOrder IsOfFinOrder.one
    (CurveGraphSanity.isEssentialCurve_right_pair.image (Homeomorph.setCongr e))

end Plane

end Published2.MappingClass.PeriodicCurveSanity
