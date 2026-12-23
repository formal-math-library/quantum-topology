import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.Polygon
import Canon.Lemmas.Skein.Stated.GluedBigons
import Canon.Lemmas.Skein.Stated.SquareEdgeChart
import Canon.Skein.CharacterVariety.Relative

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {k : Type*} [Field k]

namespace FundamentalGroupoid

/-- The `k`-point `X_{α,i,j} ↦ ρ(α)_{ij}` of `k[X_{α,i,j}]` given by `ρ`. -/
def repPoint (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    (Σ x y : FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2 → k :=
  fun x => (show SL(2, k) from ρ.map x.1.2.2) x.2.1 x.2.2

/-- The gauge action is a left action: `(gh)·ρ = g·(h·ρ)`.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
theorem gaugeAct_mul (g h : F → SL(2, k)) (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    gaugeAct (g * h) ρ = gaugeAct g (gaugeAct h ρ) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change g y.as * h y.as * (show SL(2, k) from ρ.map f) * (g x.as * h x.as)⁻¹ =
      g y.as * (h y.as * (show SL(2, k) from ρ.map f) * (h x.as)⁻¹) * (g x.as)⁻¹
    group

/-- `∆_L` is dual to the gauge action: `∆_L(X_{α,i,j})(g, ρ) = (g·ρ)(α)_{ij}`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem gaugeCoaction_eval (g : F → SL(2, k)) (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k))
    (α : Σ x y : FundamentalGroupoid F, x ⟶ y) (i j : Fin 2) :
    eval (Sum.elim (fun v : F × Fin 2 × Fin 2 => g v.1 v.2.1 v.2.2) (repPoint ρ))
      (gaugeCoaction F k (X (α, i, j))) = (show SL(2, k) from (gaugeAct g ρ).map α.2.2) i j := by
  obtain ⟨x, y, f⟩ := α
  change _ = ((g y.as * (show SL(2, k) from ρ.map f) * (g x.as)⁻¹ : SL(2, k)) :
    Matrix (Fin 2) (Fin 2) k) i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [gaugeCoaction, coordMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      repPoint]

end FundamentalGroupoid

namespace Matrix.SpecialLinearGroup

/-- `∆` is dual to the product of `SL₂^ι`: `∆(X_{v,i,j})(g, h) = (g(v) h(v))_{ij}`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem coordComul_eval (ι : Type*) (g h : ι → SL(2, k)) (v : ι) (i j : Fin 2) :
    eval (Sum.elim (fun x : ι × Fin 2 × Fin 2 => g x.1 x.2.1 x.2.2)
      (fun x => h x.1 x.2.1 x.2.2)) (coordComul k ι (X (v, i, j))) = (g v * h v) i j := by
  simp [coordComul, coordMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S` is dual to the inverse of `SL₂^ι`: `S(X_{v,i,j})(g) = (g(v)⁻¹)_{ij}`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem coordAntipode_eval (ι : Type*) (g : ι → SL(2, k)) (v : ι) (i j : Fin 2) :
    eval (fun x : ι × Fin 2 × Fin 2 => g x.1 x.2.1 x.2.2) (coordAntipode k ι (X (v, i, j))) =
      (g v)⁻¹ i j := by
  fin_cases i <;> fin_cases j <;>
    simp [coordAntipode, coordMatrix, Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.coe_inv]

end Matrix.SpecialLinearGroup

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

/-- The gauge group preserves `R_SL₂(Σ)`.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
theorem gaugeAct_mem {g : F → SL(2, k)} (hg : g ∈ S.gaugeGroup k)
    {ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ S.relativeRepresentationVariety k) :
    FundamentalGroupoid.gaugeAct g ρ ∈ S.relativeRepresentationVariety k := by
  intro x y p hp
  obtain ⟨a, t, ha⟩ : ∃ a t, S.edge a t = x := by simpa using hp 0
  obtain ⟨b, u, hb⟩ : ∃ b u, S.edge b u = y := by simpa using hp 1
  have h1 : (show SL(2, k) from
      ρ.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) = 1 := hρ x y p hp
  change g y * (show SL(2, k) from
    ρ.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) * (g x)⁻¹ = 1
  rw [h1, ← ha, ← hb, hg.2 a t, hg.2 b u]
  simp

/-- With no boundary arcs (`A = ∅`, the unmarked surface) `R_SL₂(Σ)` is every functor.
Catalogue: qt-con-representation-variety-of-the-fundamental-groupoid. -/
theorem relativeRepresentationVariety_of_isEmpty [IsEmpty S.Edge] :
    S.relativeRepresentationVariety k = univ :=
  eq_univ_of_forall fun _ _ _ p hp => by
    simpa only [iUnion_of_empty, Path.source, mem_empty_iff_false] using hp 0

/-- Every `ρ ∈ R_SL₂(Σ)` is a `k`-point of `Spec O[R_SL₂(Σ)]`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem representationIdeal_le_ker_eval {ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ S.relativeRepresentationVariety k) :
    S.representationIdeal k ≤ RingHom.ker (eval (FundamentalGroupoid.repPoint ρ)) := by
  refine sup_le ?_ ?_
  · rw [detIdeal, Ideal.span_le]
    rintro _ ⟨α, rfl⟩
    have hd : ∀ A : SL(2, k), A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := fun A => by
      rw [← Matrix.det_fin_two]; exact A.det_coe
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, Matrix.det_fin_two, coordMatrix,
      Matrix.of_apply, map_mul, eval_X, FundamentalGroupoid.repPoint]
    linear_combination hd (ρ.map α.2.2)
  · rw [Ideal.span_le]
    rintro _ (⟨x, y, z, f, h, i, j, rfl⟩ | ⟨x, y, p, i, j, hp, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, map_sub, map_add, map_mul, coordMatrix, Matrix.of_apply, eval_X,
        FundamentalGroupoid.repPoint]
      rw [Functor.map_comp, SingleObj.comp_as_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · have h1 : (show SL(2, k) from
          ρ.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) = 1 := hρ x y p hp
      simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, coordMatrix,
        Matrix.of_apply, eval_X, FundamentalGroupoid.repPoint, h1]
      fin_cases i <;> fin_cases j <;> simp

/-- Every `g : Σ → SL₂` with `g = 1₂` on `A` is a `k`-point of `Spec O[G]`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem gaugeIdeal_le_ker_eval {g : F → SL(2, k)} (hg : ∀ a t, g (S.edge a t) = 1) :
    S.gaugeIdeal k ≤ RingHom.ker (eval fun v : F × Fin 2 × Fin 2 => g v.1 v.2.1 v.2.2) := by
  refine sup_le ?_ ?_
  · rw [detIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    have hd : ∀ A : SL(2, k), A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := fun A => by
      rw [← Matrix.det_fin_two]; exact A.det_coe
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, Matrix.det_fin_two, coordMatrix,
      Matrix.of_apply, map_mul, eval_X]
    linear_combination hd (g v)
  · rw [Ideal.span_le]
    rintro _ ⟨a, t, i, j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, Matrix.sub_apply, map_sub, coordMatrix,
      Matrix.of_apply, eval_X, hg a t]
    fin_cases i <;> fin_cases j <;> simp

/-- The descended counit is evaluation at the identity: `ε(X_{v,i,j}) = δ_{ij}` in `O[G]`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem gaugeCounit_mk_X (v : F) (i j : Fin 2) :
    S.gaugeCounit k (Ideal.Quotient.mk _ (X (v, i, j))) = if i = j then 1 else 0 := by
  simp only [gaugeCounit, coordCounit, Matrix.one_apply, Ideal.Quotient.liftₐ_apply,
    coe_aeval_eq_eval, Ideal.Quotient.lift_mk, eval_X]

/-- The descended coproduct on generators: `∆(X_{v,i,j}) = ∑ₗ X_{v,i,l} ⊗ X_{v,l,j}` in
`O[G] ⊗ O[G]` (`∆(M(v)) = M(v) ⊠ M(v)`).
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem gaugeComul_mk_X (v : F) (i j : Fin 2) :
    S.gaugeComul k (Ideal.Quotient.mk _ (X (v, i, j))) =
      ∑ l : Fin 2, Ideal.Quotient.mk (S.gaugeIdeal k) (X (v, i, l)) ⊗ₜ[k]
        Ideal.Quotient.mk (S.gaugeIdeal k) (X (v, l, j)) := by
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    coordComul, coordMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, rename_X,
    AlgHom.coe_toRingHom, AlgHom.comp_apply, aeval_X, map_sum, map_mul, Sum.elim_inl,
    Sum.elim_inr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The counit law of the descended `O[G]`: `(ε ⊗ id) ∘ ∆ = id`.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem gaugeCounit_comul (x : S.GaugeCoordinateRing k) :
    Algebra.TensorProduct.lid k (S.GaugeCoordinateRing k)
      (Algebra.TensorProduct.map (S.gaugeCounit k) (AlgHom.id k (S.GaugeCoordinateRing k))
        (S.gaugeComul k x)) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes,
      AlgHom.commutes, AlgEquiv.commutes]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    obtain ⟨v, i, j⟩ := n
    rw [map_mul, map_mul, map_mul, map_mul, hp, gaugeComul_mk_X]
    fin_cases i <;>
      simp only [gaugeCounit, coordCounit, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, Ideal.Quotient.liftₐ_apply,
        coe_aeval_eq_eval, Ideal.Quotient.lift_mk, eval_X, Matrix.one_apply_eq, AlgHom.coe_id,
        id_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
        TensorProduct.zero_tmul, add_zero, zero_add, Algebra.TensorProduct.lid_tmul, one_smul]

/-- The descended `∆_L` on generators is `gaugeCoaction` followed by the two quotient maps.
Catalogue: qt-con-coordinate-rings-of-the-representation-space-and-the-gauge-g. -/
theorem representationCoaction_mk_X (α : Σ x y : _root_.FundamentalGroupoid F, x ⟶ y)
    (i j : Fin 2) :
    S.representationCoaction k (Ideal.Quotient.mk _ (X (α, i, j))) =
      aeval (Sum.elim (fun v => (Algebra.TensorProduct.includeLeft :
          S.GaugeCoordinateRing k →ₐ[k] _ ⊗[k] S.RepresentationCoordinateRing k)
            (Ideal.Quotient.mk _ (X v)))
        fun β => (Algebra.TensorProduct.includeRight :
          S.RepresentationCoordinateRing k →ₐ[k] S.GaugeCoordinateRing k ⊗[k] _)
            (Ideal.Quotient.mk _ (X β)))
        (FundamentalGroupoid.gaugeCoaction F k (X (α, i, j))) :=
  rfl

/-- With no relations, `R_SL₂(Σ, P)` is all of `SL₂^G`.
Catalogue: qt-con-discrete-representation-space-from-a-finite-presentation. -/
theorem representationSpace_of_isEmpty (G : S.GroupoidGenerators) (base : Empty → G.Vertex)
    (word : ∀ j, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base j) (base j)) :
    GroupoidGenerators.representationSpace k S G base word = univ :=
  eq_univ_of_forall fun _ j => j.elim

/-- The one-letter relation `β_i = 1` forces `ρ(β_i) = 1₂`.
Catalogue: qt-con-discrete-representation-space-from-a-finite-presentation. -/
theorem eq_one_of_mem_representationSpace_loop (G : S.GroupoidGenerators) (i : G.ι)
    (h : G.src i = G.tgt i) (ρ : G.ι → SL(2, k))
    (hρ : ρ ∈ GroupoidGenerators.representationSpace k S G (κ := Unit) (fun _ => G.src i)
      (fun _ => Quiver.Path.nil.cons (Sum.inl ⟨i, rfl, h.symm⟩ :
        @Quiver.Hom (Quiver.Symmetrify G.Vertex) _ (G.src i) (G.src i)))) :
    ρ i = 1 := by
  have h1 := hρ ()
  exact (mul_one (ρ i)).symm.trans h1

/-- For `V = {v_a}` all vertices are marked: `G_V = SL₂^∅` is trivial, `X_SL₂(Σ, P) = R_SL₂(Σ, P)`.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem discreteGaugeGroup_id_eq_bot : discreteGaugeGroup k (id : S.Edge → S.Edge) = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  exact ⟨fun h => funext h, fun h a => by simp [h]⟩

/-- `Res` is equivariant along `G → G_V`, `g ↦ g|_V`: `Res(g·ρ) = g|_V · Res(ρ)`.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem restrict_gaugeAct (G : S.GroupoidGenerators) (g : F → SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    G.restrict (FundamentalGroupoid.gaugeAct g ρ) =
      discreteGaugeAct G.src G.tgt (fun a => g (S.basepoint a)) (G.restrict ρ) :=
  rfl

/-- `Res` is invariant under the gauge group `G`, so `Ψ_P` is defined on `X_SL₂(Σ)`.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem restrict_gaugeAct_of_mem (G : S.GroupoidGenerators) {g : F → SL(2, k)}
    (hg : g ∈ S.gaugeGroup k) (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    G.restrict (FundamentalGroupoid.gaugeAct g ρ) = G.restrict ρ := by
  rw [restrict_gaugeAct]
  funext i
  change g (S.basepoint (G.tgt i)) * G.restrict ρ i * (g (S.basepoint (G.src i)))⁻¹ =
    G.restrict ρ i
  simp only [ArcMarkedSurface.basepoint, hg.2, one_mul, inv_one, mul_one]

/-- `g = 1` acts trivially on the left: `1 ▷ ρ = ρ`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcLeftAction_one (a : S.Edge) (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    S.arcLeftAction a 1 ρ = ρ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (range (S.edge a)).mulIndicator (fun _ => (1 : SL(2, k))) y.as *
      (show SL(2, k) from ρ.map f) * ((range (S.edge a)).mulIndicator (fun _ => 1) x.as)⁻¹ =
        (show SL(2, k) from ρ.map f)
    simp only [mulIndicator_one, one_mul, inv_one, mul_one]

/-- `g = 1` acts trivially on the right: `ρ ◁ 1 = ρ`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcRightAction_one (a : S.Edge)
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) : S.arcRightAction a 1 ρ = ρ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (range (S.edge a)).mulIndicator (fun _ => (1 : SL(2, k))⁻¹) y.as *
      (show SL(2, k) from ρ.map f) * ((range (S.edge a)).mulIndicator (fun _ => 1⁻¹) x.as)⁻¹ =
        (show SL(2, k) from ρ.map f)
    simp only [inv_one, mulIndicator_one, one_mul, mul_one]

/-- `∆^L_a` is a left coaction: `g ▷ (h ▷ ρ) = (gh) ▷ ρ`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcLeftAction_mul (a : S.Edge) (g h : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    S.arcLeftAction a (g * h) ρ = S.arcLeftAction a g (S.arcLeftAction a h ρ) := by
  simp only [ArcMarkedSurface.arcLeftAction, ← FundamentalGroupoid.gaugeAct_mul]
  congr 1
  funext x
  by_cases hx : x ∈ range (S.edge a) <;> simp [hx]

/-- `∆^R_a` is a right coaction: `(ρ ◁ h) ◁ g = ρ ◁ (hg)`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcRightAction_mul (a : S.Edge) (g h : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    S.arcRightAction a g (S.arcRightAction a h ρ) = S.arcRightAction a (h * g) ρ := by
  simp only [ArcMarkedSurface.arcRightAction, ← FundamentalGroupoid.gaugeAct_mul]
  congr 1
  funext x
  by_cases hx : x ∈ range (S.edge a) <;> simp [hx]

/-- `∆^L_a` commutes with the gauge group, so it descends to `X_SL₂(Σ)`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem gaugeAct_arcLeftAction {g' : F → SL(2, k)} (hg' : g' ∈ S.gaugeGroup k) (a : S.Edge)
    (g : SL(2, k)) (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k)) :
    FundamentalGroupoid.gaugeAct g' (S.arcLeftAction a g ρ) =
      S.arcLeftAction a g (FundamentalGroupoid.gaugeAct g' ρ) := by
  simp only [ArcMarkedSurface.arcLeftAction, ← FundamentalGroupoid.gaugeAct_mul]
  congr 1
  funext x
  by_cases hx : x ∈ range (S.edge a)
  · obtain ⟨t, rfl⟩ := hx
    simp [hg'.2 a t]
  · simp [hx]

open Classical in
/-- `∆^L_a` is dual to `arcLeftAction`: `∆^L_a(X_{α,i,j})(g, ρ) = (g ▷ ρ)(α)_{ij}`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcLeftCoaction_eval (a : S.Edge) (g : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k))
    (α : Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) (i j : Fin 2) :
    eval (Sum.elim (fun x : Unit × Fin 2 × Fin 2 => g x.2.1 x.2.2)
      (FundamentalGroupoid.repPoint ρ)) (S.arcLeftCoaction k a (X (α, i, j))) =
      (show SL(2, k) from (S.arcLeftAction a g ρ).map α.2.2) i j := by
  obtain ⟨x, y, f⟩ := α
  change _ = (((range (S.edge a)).mulIndicator (fun _ => g) y.as *
    (show SL(2, k) from ρ.map f) * ((range (S.edge a)).mulIndicator (fun _ => g) x.as)⁻¹ :
      SL(2, k)) : Matrix (Fin 2) (Fin 2) k) i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  by_cases hy : y.as ∈ range (S.edge a) <;> by_cases hx : x.as ∈ range (S.edge a) <;>
    simp only [ArcMarkedSurface.arcLeftCoaction, aeval_X, Set.mulIndicator_apply, hx, hy, if_true,
      if_false] <;>
    fin_cases i <;> fin_cases j <;>
    simp [coordMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      FundamentalGroupoid.repPoint]

open Classical in
/-- `∆^R_a` is dual to `arcRightAction`: `∆^R_a(X_{α,i,j})(ρ, g) = (ρ ◁ g)(α)_{ij}`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem arcRightCoaction_eval (a : S.Edge) (g : SL(2, k))
    (ρ : _root_.FundamentalGroupoid F ⥤ SingleObj SL(2, k))
    (α : Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) (i j : Fin 2) :
    eval (Sum.elim (FundamentalGroupoid.repPoint ρ)
      (fun x : Unit × Fin 2 × Fin 2 => g x.2.1 x.2.2)) (S.arcRightCoaction k a (X (α, i, j))) =
      (show SL(2, k) from (S.arcRightAction a g ρ).map α.2.2) i j := by
  obtain ⟨x, y, f⟩ := α
  change _ = (((range (S.edge a)).mulIndicator (fun _ => g⁻¹) y.as *
    (show SL(2, k) from ρ.map f) * ((range (S.edge a)).mulIndicator (fun _ => g⁻¹) x.as)⁻¹ :
      SL(2, k)) : Matrix (Fin 2) (Fin 2) k) i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  by_cases hy : y.as ∈ range (S.edge a) <;> by_cases hx : x.as ∈ range (S.edge a) <;>
    simp only [ArcMarkedSurface.arcRightCoaction, aeval_X, Set.mulIndicator_apply, hx, hy, if_true,
      if_false] <;>
    fin_cases i <;> fin_cases j <;>
    simp [coordMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      FundamentalGroupoid.repPoint, Matrix.SpecialLinearGroup.coe_inv, Matrix.vecMul, dotProduct]

/-- The descended `∆^L_a` on generators is `arcLeftCoaction` followed by the two quotient maps.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem representationArcLeftCoaction_mk_X (a : S.Edge)
    (α : Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) (i j : Fin 2) :
    S.representationArcLeftCoaction k a (Ideal.Quotient.mk _ (X (α, i, j))) =
      aeval (Sum.elim (fun u => (Algebra.TensorProduct.includeLeft :
          CoordinateRing Unit k →ₐ[k] _ ⊗[k] S.RepresentationCoordinateRing k)
            (Ideal.Quotient.mk _ (X u)))
        fun β => (Algebra.TensorProduct.includeRight :
          S.RepresentationCoordinateRing k →ₐ[k] CoordinateRing Unit k ⊗[k] _)
            (Ideal.Quotient.mk _ (X β)))
        (S.arcLeftCoaction k a (X (α, i, j))) :=
  rfl

/-- The descended `∆^R_a` on generators is `arcRightCoaction` followed by the two quotient maps.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem representationArcRightCoaction_mk_X (a : S.Edge)
    (α : Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) (i j : Fin 2) :
    S.representationArcRightCoaction k a (Ideal.Quotient.mk _ (X (α, i, j))) =
      aeval (Sum.elim (fun β => (Algebra.TensorProduct.includeLeft :
          S.RepresentationCoordinateRing k →ₐ[k] _ ⊗[k] CoordinateRing Unit k)
            (Ideal.Quotient.mk _ (X β)))
        fun u => (Algebra.TensorProduct.includeRight :
          CoordinateRing Unit k →ₐ[k] S.RepresentationCoordinateRing k ⊗[k] _)
            (Ideal.Quotient.mk _ (X u)))
        (S.arcRightCoaction k a (X (α, i, j))) :=
  rfl

open Classical in
/-- The counit law of the descended `∆^L_a`: `(ε ⊗ id) ∘ ∆^L_a = id`, for `ε(N) = 1₂` on `O[SL₂]`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem representationArcLeftCoaction_counit (ε : CoordinateRing Unit k →ₐ[k] k)
    (hε : ∀ i j, ε (Ideal.Quotient.mk _ (X ((), i, j))) = (1 : Matrix (Fin 2) (Fin 2) k) i j)
    (a : S.Edge) (x : S.RepresentationCoordinateRing k) :
    Algebra.TensorProduct.lid k (S.RepresentationCoordinateRing k)
      (Algebra.TensorProduct.map ε (AlgHom.id k (S.RepresentationCoordinateRing k))
        (S.representationArcLeftCoaction k a x)) = x := by
  set Ψ := (Algebra.TensorProduct.lid k (S.RepresentationCoordinateRing k)).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k (S.RepresentationCoordinateRing k)))
  set g' : (Unit × Fin 2 × Fin 2) ⊕ ((Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2)
      → S.RepresentationCoordinateRing k :=
    Sum.elim (fun u => algebraMap k _ (ε (Ideal.Quotient.mk _ (X u))))
      fun β => Ideal.Quotient.mk _ (X β)
  suffices h : Ψ.comp (S.representationArcLeftCoaction k a) = AlgHom.id k _ from
    DFunLike.congr_fun h x
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨α, i, j⟩ => ?_)
  have hN : (aeval g').mapMatrix ((coordMatrix Unit k ()).map (rename Sum.inl)) = 1 := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inl, hε, g']
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap k _), map_one, map_zero]
  have hM : (aeval g').mapMatrix ((coordMatrix _ k α).map (rename Sum.inr)) =
      (Ideal.Quotient.mkₐ k _).mapMatrix (coordMatrix _ k α) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inr, Ideal.Quotient.mkₐ_eq_mk, g']
  have hg : Ψ.comp (aeval (Sum.elim (fun u => (Algebra.TensorProduct.includeLeft :
      CoordinateRing Unit k →ₐ[k] _ ⊗[k] S.RepresentationCoordinateRing k)
        (Ideal.Quotient.mk _ (X u))) fun β => (Algebra.TensorProduct.includeRight :
      S.RepresentationCoordinateRing k →ₐ[k] CoordinateRing Unit k ⊗[k] _)
        (Ideal.Quotient.mk _ (X β)))) = aeval g' := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rcases u with u | β <;>
      simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Sum.elim_inl, Sum.elim_inr, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.lid_tmul, one_smul, Algebra.algebraMap_eq_smul_one, Ψ, g']
  have key := congrFun (congrFun (show (coordMatrix _ k α).map
      ((aeval g').comp (S.arcLeftCoaction k a)) =
      (Ideal.Quotient.mkₐ k _).mapMatrix (coordMatrix _ k α) by
    have h : (coordMatrix _ k α).map ((aeval g').comp (S.arcLeftCoaction k a)) =
        (aeval g').mapMatrix ((if α.2.1.as ∈ range (S.edge a) then
          (coordMatrix Unit k ()).map (rename Sum.inl) else 1) *
          (coordMatrix _ k α).map (rename Sum.inr) *
          (if α.1.as ∈ range (S.edge a) then
            (coordMatrix Unit k ()).map (rename Sum.inl) else 1).adjugate) := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply,
        AlgHom.comp_apply, ArcMarkedSurface.arcLeftCoaction, aeval_X]
    rw [h, map_mul, map_mul, AlgHom.map_adjugate, hM]
    split_ifs <;> simp only [hN, map_one, Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_one]) i) j
  simp only [Matrix.map_apply, AlgHom.mapMatrix_apply, coordMatrix, Matrix.of_apply] at key
  change Ψ (S.representationArcLeftCoaction k a (Ideal.Quotient.mk _ (X (α, i, j)))) =
    Ideal.Quotient.mk _ (X (α, i, j))
  rw [representationArcLeftCoaction_mk_X, ← AlgHom.comp_apply Ψ, hg, ← AlgHom.comp_apply, key,
    Ideal.Quotient.mkₐ_eq_mk]

open Classical in
/-- The counit law of the descended `∆^R_a`: `(id ⊗ ε) ∘ ∆^R_a = id`, for `ε(N) = 1₂` on `O[SL₂]`.
Catalogue: qt-con-poisson-comodule-maps-on-relative-character-varieties-from-g. -/
theorem representationArcRightCoaction_counit (ε : CoordinateRing Unit k →ₐ[k] k)
    (hε : ∀ i j, ε (Ideal.Quotient.mk _ (X ((), i, j))) = (1 : Matrix (Fin 2) (Fin 2) k) i j)
    (a : S.Edge) (x : S.RepresentationCoordinateRing k) :
    Algebra.TensorProduct.rid k k (S.RepresentationCoordinateRing k)
      (Algebra.TensorProduct.map (AlgHom.id k (S.RepresentationCoordinateRing k)) ε
        (S.representationArcRightCoaction k a x)) = x := by
  set Ψ := (Algebra.TensorProduct.rid k k (S.RepresentationCoordinateRing k)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (S.RepresentationCoordinateRing k)) ε)
  set g' : ((Σ x y : _root_.FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2) ⊕ (Unit × Fin 2 × Fin 2)
      → S.RepresentationCoordinateRing k :=
    Sum.elim (fun β => Ideal.Quotient.mk _ (X β))
      fun u => algebraMap k _ (ε (Ideal.Quotient.mk _ (X u)))
  suffices h : Ψ.comp (S.representationArcRightCoaction k a) = AlgHom.id k _ from
    DFunLike.congr_fun h x
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨α, i, j⟩ => ?_)
  have hN : (aeval g').mapMatrix ((coordMatrix Unit k ()).map (rename Sum.inr)) = 1 := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inr, hε, g']
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap k _), map_one, map_zero]
  have hM : (aeval g').mapMatrix ((coordMatrix _ k α).map (rename Sum.inl)) =
      (Ideal.Quotient.mkₐ k _).mapMatrix (coordMatrix _ k α) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply, rename_X,
      aeval_X, Sum.elim_inl, Ideal.Quotient.mkₐ_eq_mk, g']
  have hg : Ψ.comp (aeval (Sum.elim (fun β => (Algebra.TensorProduct.includeLeft :
      S.RepresentationCoordinateRing k →ₐ[k] _ ⊗[k] CoordinateRing Unit k)
        (Ideal.Quotient.mk _ (X β))) fun u => (Algebra.TensorProduct.includeRight :
      CoordinateRing Unit k →ₐ[k] S.RepresentationCoordinateRing k ⊗[k] _)
        (Ideal.Quotient.mk _ (X u)))) = aeval g' := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rcases u with β | u <;>
      simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Sum.elim_inl, Sum.elim_inr, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        Algebra.TensorProduct.rid_tmul, one_smul, Algebra.algebraMap_eq_smul_one, Ψ, g']
  have key := congrFun (congrFun (show (coordMatrix _ k α).map
      ((aeval g').comp (S.arcRightCoaction k a)) =
      (Ideal.Quotient.mkₐ k _).mapMatrix (coordMatrix _ k α) by
    have h : (coordMatrix _ k α).map ((aeval g').comp (S.arcRightCoaction k a)) =
        (aeval g').mapMatrix ((if α.2.1.as ∈ range (S.edge a) then
          ((coordMatrix Unit k ()).map (rename Sum.inr)).adjugate else 1) *
          (coordMatrix _ k α).map (rename Sum.inl) *
          (if α.1.as ∈ range (S.edge a) then
            (coordMatrix Unit k ()).map (rename Sum.inr) else 1)) := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coordMatrix, Matrix.of_apply,
        AlgHom.comp_apply, ArcMarkedSurface.arcRightCoaction, aeval_X]
    rw [h, map_mul, map_mul, hM]
    split_ifs <;> simp only [AlgHom.map_adjugate, hN, map_one, Matrix.adjugate_one,
      Matrix.one_mul, Matrix.mul_one]) i) j
  simp only [Matrix.map_apply, AlgHom.mapMatrix_apply, coordMatrix, Matrix.of_apply] at key
  change Ψ (S.representationArcRightCoaction k a (Ideal.Quotient.mk _ (X (α, i, j)))) =
    Ideal.Quotient.mk _ (X (α, i, j))
  rw [representationArcRightCoaction_mk_X, ← AlgHom.comp_apply Ψ, hg, ← AlgHom.comp_apply, key,
    Ideal.Quotient.mkₐ_eq_mk]

open Classical in
/-- The orientation `o⁺` induced from `Σ` has `o(a) = +1` on every arc.
Catalogue: qt-not-notation-for-boundary-arc-orientation-signs-and-matrix-coeff. -/
theorem boundaryArcSign_induced [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1))
    (a : S.Edge) :
    S.boundaryArcSign o (fun b => if S.EdgeLT o b (S.edge b 0) (S.edge b 1) then 1 else -1) a =
      1 := by
  by_cases hP : S.EdgeLT o a (S.edge a 0) (S.edge a 1) <;>
    simp [ArcMarkedSurface.boundaryArcSign, hP]

/-- `U(β ≫ α) = U(α) U(β)`: `U` is multiplicative in the source's order (`αβ`, `β` first).
Catalogue: qt-not-notation-for-boundary-arc-orientation-signs-and-matrix-coeff. -/
theorem holonomyMatrix_comp {x y z : _root_.FundamentalGroupoid F} (f : x ⟶ y) (h : y ⟶ z) :
    S.holonomyMatrix k (f ≫ h) = S.holonomyMatrix k h * S.holonomyMatrix k f := by
  ext i j ρ
  simp only [ArcMarkedSurface.holonomyMatrix, ArcMarkedSurface.matrixCoeff, Matrix.of_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  rw [Functor.map_comp, SingleObj.comp_as_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- The generators `X_{α,i,j}`, `∂α ⊂ A`, hence all of `O_A`, are gauge invariant (regular
functions on `X_SL₂(Σ)`).
Catalogue: qt-def-goldman-bracket. -/
theorem arcCoefficientRing_gaugeAct {g : F → SL(2, k)} (hg : g ∈ S.gaugeGroup k)
    (ρ : S.relativeRepresentationVariety k) {f : S.relativeRepresentationVariety k → k}
    (hf : f ∈ S.arcCoefficientRing k) : f ⟨_, S.gaugeAct_mem hg ρ.2⟩ = f ρ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x, y, α, i, j, hx, hy, rfl⟩ := hf
    simp only [mem_iUnion, mem_range] at hx hy
    obtain ⟨a, t, hx⟩ := hx
    obtain ⟨b, u, hy⟩ := hy
    change ((g y.as * (show SL(2, k) from ρ.1.map α) * (g x.as)⁻¹ : SL(2, k))) i j =
      (show SL(2, k) from ρ.1.map α) i j
    rw [← hx, ← hy, hg.2 a t, hg.2 b u]
    simp
  | algebraMap r => rfl
  | add f₁ f₂ _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
  | mul f₁ f₂ _ _ h₁ h₂ => simp only [Pi.mul_apply, h₁, h₂]

/-- At a trivial holonomy the variation is the matrix coefficient: `D(Y) = Y_{ij}` on a constant
path.
Catalogue: qt-def-goldman-bracket. -/
theorem arcVariation_refl (ρ : S.relativeRepresentationVariety k) (x : F) (s : I) (i j : Fin 2)
    (Y : LieAlgebra.SpecialLinear.sl (Fin 2) k) :
    arcVariation ρ (Path.refl x) s i j Y = (Y : Matrix (Fin 2) (Fin 2) k) i j := by
  have h : ∀ {t₀ t₁ : ℝ} (h : t₀ ≤ t₁), (show SL(2, k) from ρ.1.map (FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk ((Path.refl x).truncateOfLE h)))) = 1 := by
    intro t₀ t₁ h
    change (show SL(2, k) from ρ.1.map (𝟙 (⟨x⟩ : _root_.FundamentalGroupoid F))) = 1
    rw [ρ.1.map_id]
    rfl
  simp only [arcVariation, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, Matrix.entryLinearMap_apply, LieHom.coe_toLinearMap,
    LieSubalgebra.coe_incl, h, Matrix.SpecialLinearGroup.coe_one, one_mul, mul_one]

end ArcMarkedSurface

namespace ComplementaryLemmas

open RelativeCharacter

variable {S : ArcMarkedSurface 𝓝 F}

/-- A representation `ρ` has a class in `X_SL₂(Σ)`, the evaluation of the coinvariant functions at
`ρ`, and its matrices at generators are those of `ρ`.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem exists_generatorMatrices_eq_restrict {ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k)}
    (hρ : ρ ∈ S.relativeRepresentationVariety k) :
    ∃ φ : S.RepresentationCoordinateRing k →ₐ[k] k,
      (∀ (x y : FundamentalGroupoid F) (f : x ⟶ y) (i j : Fin 2),
        φ (Ideal.Quotient.mk _ (X (⟨x, y, f⟩, i, j))) = (show SL(2, k) from ρ.map f) i j) ∧
      ∀ G : S.GroupoidGenerators,
        generatorMatrices G (φ.comp (characterCoordinateRing k S).val) = G.restrict ρ := by
  have h := fun (x y : FundamentalGroupoid F) (f : x ⟶ y) =>
    pointMatrix_representationPoint (S := S) (k := k) ρ hρ f
  exact ⟨representationPoint ρ hρ, fun x y f i j =>
    congrFun (congrFun (congrArg Subtype.val (h x y f)) i) j, fun G => funext fun i => h _ _ _⟩

/-- Coinvariant functions have the same values at `ρ` and at `g·ρ`, for every `g : Σ → SL₂` with
`g = 1₂` on the arcs, of finite support or not.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem apply_eq_of_gaugeAct {g : F → SL(2, k)} (hg : ∀ a t, g (S.edge a t) = 1)
    {ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, k)}
    {φ φ' : S.RepresentationCoordinateRing k →ₐ[k] k}
    (hφ : ∀ (x y : FundamentalGroupoid F) (f : x ⟶ y) (i j : Fin 2),
      φ (Ideal.Quotient.mk _ (X (⟨x, y, f⟩, i, j))) = (show SL(2, k) from ρ.map f) i j)
    (hφ' : ∀ (x y : FundamentalGroupoid F) (f : x ⟶ y) (i j : Fin 2),
      φ' (Ideal.Quotient.mk _ (X (⟨x, y, f⟩, i, j))) =
        (show SL(2, k) from (FundamentalGroupoid.gaugeAct g ρ).map f) i j)
    {u : S.RepresentationCoordinateRing k} (hu : u ∈ characterCoordinateRing k S) :
    φ' u = φ u := by
  have h : φ' = gaugeChange g hg φ := by
    refine Ideal.Quotient.algHom_ext _ (algHom_ext ?_)
    rintro ⟨⟨x, y, f⟩, i, j⟩
    refine (hφ' x y f i j).trans ?_
    have h1 : pointMatrix φ f = (show SL(2, k) from ρ.map f) :=
      Subtype.ext (Matrix.ext (hφ x y f))
    have h2 := pointMatrix_gaugeChange g hg φ f
    rw [h1] at h2
    exact (congrFun (congrFun (congrArg Subtype.val h2) i) j).symm
  rw [h, gaugeChange_apply_of_mem g hg φ hu]

/-- The matrices of generators identify the points of `X_SL₂(Σ)` with the discrete representation
space, for a presentation of the groupoid on the midpoints of the arcs and an arc on every
component.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem injective_generatorMatrices_and_range_eq (hS : ∀ v, ∃ a, Joined (S.basepoint a) v)
    (G : S.GroupoidGenerators) {κ : Type} {base : κ → G.Vertex}
    {word : ∀ j, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base j) (base j)}
    (hG : G.IsPresentation base word) :
    Function.Injective (generatorMatrices G : S.GaugeQuotient k → G.ι → SL(2, k)) ∧
      range (generatorMatrices G : S.GaugeQuotient k → G.ι → SL(2, k)) =
        ArcMarkedSurface.GroupoidGenerators.representationSpace k S G base word :=
  ⟨generatorMatrices_injective hS G hG.2.1, range_generatorMatrices hS G hG⟩

variable (k) in
/-- The relative character variety of a disc with one arc is a point.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem existsUnique_gaugeQuotient_disc :
    ∃ x : SquareEdgeChart.surface.GaugeQuotient k, ∀ y, y = x := by
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
  have h := bijective_generatorMatrices_star (S := SquareEdgeChart.surface) (k := k) ()
    fun _ => Path.refl _
  obtain ⟨x, -⟩ := h.2 1
  exact ⟨x, fun y => h.1 (funext fun b => (b.2 rfl).elim)⟩

/-- A path from one arc of the bigon to the other generates the groupoid on the midpoints of the two
arcs. -/
def bigonGenerators
    (β : Path (GluedBigons.bigon.basepoint false) (GluedBigons.bigon.basepoint true)) :
    GluedBigons.bigon.GroupoidGenerators where
  ι := Unit
  src _ := false
  tgt _ := true
  path _ := β
  eq_top P hP h := by
    have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
      (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
    refine eq_top_iff.2 ((Subgroupoid.le_iff _ _).2 fun {a b} f _ => ?_)
    have hg : ∃ g : a ⟶ b, g ∈ P.arrows a b := by
      rcases a with _ | _ <;> rcases b with _ | _
      exacts [⟨_, hP.id_mem _⟩, ⟨_, h ()⟩, ⟨_, P.inv (h ())⟩, ⟨_, hP.id_mem _⟩]
    obtain ⟨g, hg⟩ := hg
    have hf : f = g :=
      InducedCategory.hom_ext (Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _)
    exact hf ▸ hg

/-- The relative character variety of the bigon is `SL₂`: a point of it is given by the matrix of a
path from one arc to the other.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem bijective_generatorMatrices_bigon
    (β : Path (GluedBigons.bigon.basepoint false) (GluedBigons.bigon.basepoint true)) :
    Function.Bijective fun x : GluedBigons.bigon.GaugeQuotient k =>
      generatorMatrices (bigonGenerators β) x () := by
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by simp⟩
  let γ : ∀ b, Path (GluedBigons.bigon.basepoint false) (GluedBigons.bigon.basepoint b) :=
    fun b => Bool.rec (Path.refl _) β b
  have h := bijective_generatorMatrices_star (S := GluedBigons.bigon) (k := k) false γ
  refine ⟨fun x y hxy => h.1 (funext ?_), fun A => ?_⟩
  · rintro ⟨_ | _, hb⟩
    exacts [(hb rfl).elim, hxy]
  · obtain ⟨x, hx⟩ := h.2 fun _ => A
    exact ⟨x, congrFun hx ⟨true, Bool.noConfusion⟩⟩

/-- The trace function of a loop is a function on `X_SL₂(Σ)`.
Catalogue: qt-con-discrete-gauge-group-discrete-character-variety-and-comparis. -/
theorem trace_mem_characterCoordinateRing {x : FundamentalGroupoid F} (f : x ⟶ x) :
    Ideal.Quotient.mk _ (X (⟨x, x, f⟩, 0, 0)) + Ideal.Quotient.mk _ (X (⟨x, x, f⟩, 1, 1)) ∈
      characterCoordinateRing k S := by
  have h := trace_map_gaugeCoaction (S := S) (k := k)
    (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight f
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
  exact (map_add (S.representationCoaction k) _ _).trans (h.trans
    (map_add (Algebra.TensorProduct.includeRight (R := k) (A := S.GaugeCoordinateRing k)) _ _).symm)

end ComplementaryLemmas

end
