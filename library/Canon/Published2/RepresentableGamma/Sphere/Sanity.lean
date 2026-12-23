/-
Tests for the map from the wedge of sphere spectra to the spectrum of `Γ^m`.
-/
import Canon.CobordismProgram.DeloopingSpectrum.Sanity
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.Links2.FreeSpectrum.Suspension
import Canon.Published2.RepresentableGamma.Sphere

/-!
# Tests for the map from the wedge of sphere spectra to the spectrum of `Γ^m`

* It is the map from the wedge to the product: followed by the projection to the factor `j` it is
  the identity on the copy `j` of the sphere spectrum and trivial on the others.
* For `m = 1` it is an isomorphism of spectra.
* For a map from `Γ^m` to a Γ-space `A` the composite with the map of the spectra is the map given
  by the images of the `m` vertices, which are vertices of `A` at `⟨1⟩`.
-/

namespace Published2.RepresentableGamma.SphereSanity

open CategoryTheory HigherCat Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CobordismProgram FreeSpectrum

universe u

variable {m : ℕ}

/-- The pointed map from `m` points with a disjoint base point to the level `0` of the spectrum of a
Γ-space `A` that is given by vertices of `A` at `⟨1⟩`. -/
noncomputable def ofVertices {A : SegalGamma ⥤ SSet.{u}}
    (a : Fin m → (A.obj ((1 : ℕ) : SegalGamma)) _⦋0⦌) :
    (disjointBasepoint SSet.{u}).obj (∐ fun _ : Fin m => 𝟙_ SSet) ⟶
      (evaluation 0).obj (deloopingSpectrumSSet A) :=
  Under.homMk (coprod.desc (Sigma.desc fun k => SSet.const (Quot.mk _ (some (a k))))
    ((deloopingSpectrumSSet A).base 0)) (coprod.inr_desc _ _)

/-- The restriction to one of the `m` points of the map that takes each of them to a vertex. -/
theorem ι_comp_desc {X : SSet.{u}} (a : Fin m → X _⦋0⦌) (k : Fin m) :
    Sigma.ι (fun _ : Fin m => 𝟙_ SSet.{u}) k ≫ Sigma.desc (fun k => SSet.const (a k)) =
      SSet.const (a k) :=
  Sigma.ι_desc _ _

/-- **Maps to a Γ-space.** The composite with the map of spectra of a map `φ` from `Γ^m` to a
Γ-space is the map of spectra that corresponds to the images of the `m` vertices under `φ`. -/
theorem ofSphere_comp_map {A : SegalGamma ⥤ SSet.{u}}
    (φ : gammaSpace.obj (op (m : SegalGamma)) ⟶ A) :
    ofSphere m ≫ deloopingSpectrumSSetFunctor.map φ =
      FreeSpectrumMap.ofLevel 0 (ofVertices fun k =>
        (φ.app ((1 : ℕ) : SegalGamma)).app (op ⦋0⦌) ⟨SegalGamma.segalMorphism m k⟩) := by
  refine ((adjunction 0).homEquiv_naturality_right_symm _ _).symm.trans ?_
  refine congrArg (FreeSpectrumMap.ofLevel 0) (Under.UnderMorphism.ext (coprod.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (coprod.inl_desc _ _)).trans
      (Eq.trans (Sigma.hom_ext _ _ fun k => ?_) (coprod.inl_desc _ _).symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι_comp_desc _ k)).trans ?_)
    exact (SSet.const_comp _ _).trans
      (ι_comp_desc (X := (deloopingSpectrumSSet A).X 0) (fun k => Quot.mk _ (some
        ((φ.app ((1 : ℕ) : SegalGamma)).app (op ⦋0⦌) ⟨SegalGamma.segalMorphism m k⟩))) k).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (coprod.inr_desc _ _)).trans
      (Eq.trans ?_ (coprod.inr_desc _ _).symm))
    rfl

/-- The level `0` of a map given by vertices. -/
theorem ι_comp_ofVertices {A : SegalGamma ⥤ SSet.{u}}
    (a : Fin m → (A.obj ((1 : ℕ) : SegalGamma)) _⦋0⦌) (k : Fin m) :
    (Sigma.ι (fun _ : Fin m => 𝟙_ SSet.{u}) k ≫ (coprod.inl : _ ⟶ _ ⨿ 𝟙_ SSet.{u})) ≫
      SSet.Spectrum.Hom.app (FreeSpectrumMap.ofLevel 0 (ofVertices a)) 0 =
        SSet.const (Quot.mk _ (some (a k))) := by
  have h : SSet.Spectrum.Hom.app (FreeSpectrumMap.ofLevel 0 (ofVertices a)) 0 =
      (ofVertices a).right :=
    congrArg CommaMorphism.right (Equiv.apply_symm_apply ((adjunction 0).homEquiv _ _) _)
  rw [h]
  exact (Category.assoc _ _ _).trans ((congrArg _ (coprod.inl_desc _ _)).trans (Sigma.ι_desc _ _))

/-- **From the wedge to the product.** The composite with the projection to the factor `j`, which
comes from the map from `⟨1⟩` to `⟨m⟩` with the value `j`, is the identity on the copy `j` of the
sphere spectrum and trivial on the others. -/
theorem ofSphere_comp_projection (j k : Fin m) :
    (Sigma.ι (fun _ : Fin m => 𝟙_ SSet.{u}) k ≫ (coprod.inl : _ ⟶ _ ⨿ 𝟙_ SSet.{u})) ≫
      SSet.Spectrum.Hom.app (ofSphere m ≫ spectrum.map (SegalGamma.ofFun fun _ => j.succ).op) 0 =
        if k = j then SSet.const (Quot.mk _ (some
          (⟨𝟙 _⟩ : ((gammaSpace.{u}.obj (op ((1 : ℕ) : SegalGamma))).obj
            ((1 : ℕ) : SegalGamma)) _⦋0⦌)))
        else (spectrum.obj (op ((1 : ℕ) : SegalGamma))).base 0 := by
  let f : @Quiver.Hom SegalGamma _ (1 : ℕ) m := SegalGamma.ofFun fun _ => j.succ
  refine (congrArg (fun g => _ ≫ SSet.Spectrum.Hom.app g 0)
    (ofSphere_comp_map (gammaSpace.map f.op))).trans ((ι_comp_ofVertices _ k).trans ?_)
  split_ifs with h
  · subst h
    refine congrArg (fun x => SSet.const (Y := (spectrum.obj (op ((1 : ℕ) : SegalGamma))).X 0)
      (Quot.mk _ (some x))) (ULift.ext _ _ ?_)
    refine SegalGamma.hom_ext fun i => ?_
    match i with
    | 0 => rfl
    | 1 => exact if_pos rfl
  · have h' : f ≫ SegalGamma.segalMorphism m k = SegalGamma.ofFun fun _ => 0 := by
      refine SegalGamma.hom_ext fun i => ?_
      match i with
      | 0 => rfl
      | 1 => exact if_neg fun e => h (Fin.ext (Nat.succ_injective e).symm)
    ext l x
    refine Quot.sound ⟨rfl, ⟨SegalGamma.ofFun fun _ => 0⟩, congrArg some (ULift.ext _ _ ?_)⟩
    exact h'.trans (SegalGamma.hom_ext fun i => by
      match i with
      | 0 => rfl
      | 1 => rfl)

section Isomorphism

open DeloopingSpectrumSanity

/-- The map from `Γ¹` to the Γ-space of the finite pointed sets that takes the value at `1`. -/
def toLabels : gammaSpace.{0}.obj (op ((1 : ℕ) : SegalGamma)) ⟶ labels where
  app m := { app := fun k => ↾fun x => x.down.hom.toFun 1 }

/-- It is an isomorphism. -/
theorem isIso_toLabels : IsIso toLabels := by
  have h : ∀ (m : SegalGamma) (k : SimplexCategoryᵒᵖ), IsIso ((toLabels.app m).app k) := by
    intro m k
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ULift.ext _ _ (InducedCategory.hom_ext
      (Pointed.Hom.ext (funext fun i => ?_))), fun a =>
        ⟨⟨InducedCategory.homMk ⟨Fin.cons 0 fun _ => a, rfl⟩⟩, rfl⟩⟩
    match i with
    | 0 => exact x.down.hom.map_point.trans y.down.hom.map_point.symm
    | 1 => exact h
  have h' : ∀ m, IsIso (toLabels.app m) := fun m => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The map from `S⁰` to the level `0` of the spectrum of the finite pointed sets. -/
noncomputable def points : sphere.{0} 0 ⟶ (evaluation 0).obj (deloopingSpectrumSSet labels) :=
  Under.homMk (coprod.desc (SSet.const (Quot.mk _ (some (1 : Fin 2))))
    ((deloopingSpectrumSSet labels).base 0)) (coprod.inr_desc _ _)

/-- It is an isomorphism: the level `0` consists of two points. -/
theorem isIso_points : IsIso points := by
  let e : ∀ k, (deloopingLevel labels 0).obj k ≃ Fin 2 := label 0
  let point (i : Fin 2) : 𝟙_ SSet.{0} ⟶ 𝟙_ SSet.{0} ⨿ 𝟙_ SSet.{0} :=
    if i = 0 then coprod.inr else coprod.inl
  let back : deloopingLevel labels 0 ⟶ (𝟙_ SSet ⨿ 𝟙_ SSet : SSet.{0}) :=
    { app := fun k => ↾fun x => (point (e k x)).app k PUnit.unit
      naturality := fun k l θ => by
        ext x
        have hx : e l ((deloopingLevel labels 0).map θ x) = e k x := by
          obtain ⟨_ | a⟩ := x <;> rfl
        exact (congrArg (fun i => (point i).app l PUnit.unit) hx).trans
          (NatTrans.naturality_apply (point (e k x)) θ PUnit.unit) }
  have h0 : (coprod.inr : 𝟙_ SSet.{0} ⟶ 𝟙_ SSet ⨿ 𝟙_ SSet) ≫ points.right =
      (deloopingSpectrumSSet labels).base 0 := coprod.inr_desc _ _
  have h1 : (coprod.inl : 𝟙_ SSet.{0} ⟶ 𝟙_ SSet ⨿ 𝟙_ SSet) ≫ points.right =
      SSet.const (Quot.mk _ (some (1 : Fin 2))) := coprod.inl_desc _ _
  have hg : ∀ i k, e k (points.right.app k ((point i).app k PUnit.unit)) = i := by
    intro i k
    match i with
    | 0 =>
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h0 k)
      exact congrArg (e k) (h PUnit.unit)
    | 1 =>
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h1 k)
      exact congrArg (e k) (h PUnit.unit)
  have h : IsIso ((Under.forget (𝟙_ SSet)).map points) := by
    refine ⟨back, coprod.hom_ext ?_ ?_, ?_⟩
    · ext k u
      exact congrArg (fun i => (point i).app k PUnit.unit) (hg 1 k)
    · ext k u
      exact congrArg (fun i => (point i).app k PUnit.unit) (hg 0 k)
    · ext k x
      exact (e k).injective (hg (e k x) k)
  exact isIso_of_reflects_iso _ (Under.forget _)

/-- The same with a point that is a sum of one summand. -/
theorem isIso_ofVertices : IsIso (ofVertices (A := labels) fun _ : Fin 1 => (1 : Fin 2)) := by
  have := isIso_points
  have h : (disjointBasepoint SSet).map (Sigma.ι (fun _ : Fin 1 => 𝟙_ SSet.{0}) 0) ≫
      ofVertices (A := labels) (fun _ : Fin 1 => (1 : Fin 2)) = points := by
    refine Under.UnderMorphism.ext (coprod.hom_ext ?_ ?_)
    · refine (coprod.inl_map_assoc _ _ _).trans ((congrArg _ (coprod.inl_desc _ _)).trans ?_)
      exact (ι_comp_desc (X := (deloopingSpectrumSSet labels).X 0) (fun _ => Quot.mk _
        (some (1 : Fin 2))) 0).trans (coprod.inl_desc _ _).symm
    · refine (coprod.inr_map_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
      exact (coprod.inr_desc _ _).trans (coprod.inr_desc _ _).symm
  have h' : IsIso ((disjointBasepoint SSet).map (Sigma.ι (fun _ : Fin 1 => 𝟙_ SSet.{0}) 0)) :=
    Functor.map_isIso _ (coproductUniqueIso fun _ : Fin 1 => 𝟙_ SSet.{0}).inv
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h' ((congrArg (fun f => IsIso f) h).mpr this)

/-- **The sphere spectrum.** For `m = 1` the map is an isomorphism from the sphere spectrum to the
spectrum of `Γ¹`. -/
theorem isIso_ofSphere : IsIso (ofSphere.{0} 1) := by
  have := isIso_toLabels
  have := isIso_ofVertices
  have h : IsIso (FreeSpectrumMap.ofLevel 0 (ofVertices fun _ : Fin 1 => (1 : Fin 2))) :=
    isIso_ofLevel (E := deloopingSpectrumSSet labels) isPushout_σ_labels _
  have h' : IsIso (deloopingSpectrumSSetFunctor.map toLabels) := Functor.map_isIso _ _
  have e : ofSphere 1 ≫ deloopingSpectrumSSetFunctor.map toLabels =
      FreeSpectrumMap.ofLevel 0 (ofVertices fun _ : Fin 1 => (1 : Fin 2)) := by
    refine (ofSphere_comp_map toLabels).trans (congrArg (fun a =>
      FreeSpectrumMap.ofLevel 0 (ofVertices (A := labels) a)) (funext fun k => ?_))
    exact if_pos (congrArg (fun i : Fin 1 => i.succ.val) (Subsingleton.elim 0 k))
  have h'' : IsIso (ofSphere 1 ≫ deloopingSpectrumSSetFunctor.map toLabels) :=
    (congrArg (fun f => IsIso f) e).mpr h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ofSphere 1)
    (deloopingSpectrumSSetFunctor.map toLabels) h' h''

end Isomorphism

end Published2.RepresentableGamma.SphereSanity
