import Canon.Topology.VectorBundle.Classifying
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.Paracompact


namespace CharacteristicClassWidening

open CategoryTheory Opposite Bundle

def intFunctions : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (X.unop → ℤ)
  map f := AddCommGrpCat.ofHom
    { toFun := fun φ x => φ (f.unop x), map_zero' := rfl, map_add' := fun _ _ => rfl }

noncomputable def e₀ : RealInfinity := Finsupp.single 0 1

noncomputable def line : Grassmannian ℝ RealInfinity 1 :=
  ⟨Submodule.span ℝ {e₀}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero)]⟩

noncomputable def toLine :
    BundleMap ℝ line.1 (Trivial Prop line.1) (EuclideanSpace ℝ (Fin 1))
      (Grassmannian.Tautological ℝ RealInfinity 1) where
  baseMap _ := line
  fiberEquiv _ := LinearEquiv.refl ℝ line.1
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun x : TotalSpace line.1 (Trivial Prop line.1) =>
      (line, ((x.snd : line.1) : RealInfinity))
    exact continuous_const.prodMk (continuous_subtype_val.comp
      (continuous_snd.comp (Trivial.isInducing_toProd Prop line.1).continuous))

theorem characteristicClass_toLine
    (c : intFunctions.obj (op (TopCat.of (Grassmannian ℝ RealInfinity 1)))) :
    characteristicClass intFunctions c toLine continuous_const = fun _ : Prop => c line :=
  rfl

theorem not_paracompact_prop : ¬ (T2Space Prop ∧ ParacompactSpace Prop) := by
  rintro ⟨_, _⟩
  have h : True ⤳ False := by
    rw [specializes_iff_nhds, nhds_false]
    exact le_top
  exact cast h.eq trivial

end CharacteristicClassWidening
