import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Published2.BoundaryExcitation
import Canon.Published2.TambaraStructure.HomProfunctor

/-!
# Tests for the boundary excitation of a module functor

* The strings of the bulk act on it as on the Tambara module `Hom(-, F -)`.
* The identity functor gives the vacuum, and the composite of two module functors the fusion of
  their excitations.
* Example: over the vector spaces the functor `- ⊗ V` gives an excitation with `dim V` states
  between unit labels.
-/

namespace Published2.BoundaryExcitation.Test

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat Functor.LaxLeftLinear

universe w v u v₂ u₂

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [h : Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]

/-- The strings of the bulk act as on the Tambara module `Hom(-, F -)`. -/
theorem strip_eq_act (F : M ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C] (x : C) {a b : M}
    (e : a ⟶ F.obj b) : (ofModuleFunctor k C F).strip x a b e =
      (TambaraStructure.ofLaxLeftLinear (C := C) F).act x (a := a) (b := b) e :=
  rfl

/-- The identity functor gives the vacuum. -/
theorem exists_iso_vacuum :
    letI := ModuleEnd.idLeftLinear (C := C) (M := M)
    ∃ i : ofModuleFunctor k C (𝟭 M) ≅ TensorCat.BoundaryExcitation.vacuum k C M,
      ∀ (a b : M) (e : a ⟶ b), i.hom.app a b e = e := by
  let _ := ModuleEnd.idLeftLinear (C := C) (M := M)
  refine ⟨⟨⟨fun a b => LinearMap.id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun x a b e => ?_⟩,
    ⟨fun a b => LinearMap.id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun x a b e => ?_⟩,
    rfl, rfl⟩, fun _ _ _ => rfl⟩
  · exact Category.comp_id _
  · exact (Category.comp_id _).symm

/-- A state `b ⟶ F c` after a state `a ⟶ G b`: the state `a ⟶ G b ⟶ G (F c)`. -/
def join (F G : M ⥤ M) [G.Additive] [G.Linear k] (a b c : M) :
    (b ⟶ F.obj c) →ₗ[k] (a ⟶ G.obj b) →ₗ[k] (a ⟶ G.obj (F.obj c)) :=
  LinearMap.mk₂ k (fun e e' => e' ≫ G.map e) (by simp) (by simp) (by simp) (by simp)

/-- The composite of two module functors gives the fusion of their excitations. -/
theorem exists_fusion (F G : M ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C] [G.Additive]
    [G.Linear k] [G.LeftLinear C] :
    letI := ModuleEnd.compLeftLinear (C := C) F G
    ∃ P : (ofModuleFunctor k C F).Fusion (ofModuleFunctor k C G) (ofModuleFunctor k C (F ⋙ G)),
      P.pairing = join F G := by
  let _ := ModuleEnd.compLeftLinear (C := C) F G
  refine ⟨{ pairing := join F G
            pairing_mapLeft b c f e e' := Category.assoc f e' _
            pairing_mapRight a b c c' f (e : b ⟶ F.obj c) (e' : a ⟶ G.obj b) := ?_
            balanced a b b' c f (e : b' ⟶ F.obj c) (e' : a ⟶ G.obj b) := ?_
            pairing_strip x a b c (e : b ⟶ F.obj c) (e' : a ⟶ G.obj b) := ?_
            universal a c N ν hν := ?_ }, rfl⟩
  · change e' ≫ G.map (e ≫ F.map f) = (e' ≫ G.map e) ≫ G.map (F.map f)
    simp
  · change (e' ≫ G.map f) ≫ G.map e = e' ≫ G.map (f ≫ e)
    simp
  · change (x ⊴ₗ e' ≫ μₗ G x b) ≫ G.map (x ⊴ₗ e ≫ μₗ F x c) =
      x ⊴ₗ (e' ≫ G.map e) ≫ μₗ G x (F.obj c) ≫ G.map (μₗ F x c)
    simp
  · refine ⟨ν (F.obj c) (𝟙 (F.obj c)), fun b e e' => ?_, fun h hh => LinearMap.ext fun e => ?_⟩
    · exact (hν e (𝟙 (F.obj c)) e').trans
        (congrArg (fun t => ν b t e') (Category.comp_id (e : b ⟶ F.obj c)))
    · refine (congrArg h ?_).trans (hh (F.obj c) (𝟙 (F.obj c)) e)
      change e = (e : a ⟶ G.obj (F.obj c)) ≫ G.map (𝟙 (F.obj c))
      rw [G.map_id]
      exact (Category.comp_id _).symm

end

section VectorSpaces

/-- The dimension of the space of linear maps. -/
theorem finrank_hom (V W : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (V ⟶ W) = Module.finrank ℚ V * Module.finrank ℚ W :=
  (InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv).finrank_eq.trans
    (Module.finrank_linearMap ℚ ℚ V W)

/-- Example: over the vector spaces the functor `- ⊗ V` gives an excitation with
`dim a * (dim b * dim V)` states between `a` and `b`, so with `dim V` states between unit labels. -/
theorem finrank_obj (a b V : FGModuleCat.{0} ℚ) :
    haveI := fgModuleCat_isLocallyFinite (k := ℚ)
    letI := tensorRightLeftLinear V
    Module.finrank ℚ ((ofModuleFunctor ℚ (FGModuleCat.{0} ℚ) (tensorRight V)).obj a b) =
      Module.finrank ℚ a * (Module.finrank ℚ b * Module.finrank ℚ V) :=
  (finrank_hom a (b ⊗ V)).trans (congrArg _ Module.finrank_tensorProduct)

end VectorSpaces

end Published2.BoundaryExcitation.Test
