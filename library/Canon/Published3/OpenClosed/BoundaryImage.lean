import Canon.Frobenius.OpenClosed.BoundaryTheory
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.Links3.OpenClosed.BoundaryTrace

/-!
# Adjoining the image of a projection to the boundary conditions

Let `a` be a boundary condition of an open-closed topological field theory and `p` an idempotent
endomorphism of `a`.  One may assume that `p` has an image among the boundary conditions.

## Main definitions

* `Published3.OpenClosed.WithImage p hp`: the category of boundary conditions together with the
  image of `p`.
* `Published3.OpenClosed.adjoinImage T p hp`: the theory `T` on this larger category.
-/

open CategoryTheory Idempotents OpenClosed Published3.BoundaryTheory

universe u v u₁ w

noncomputable section

namespace Published3.OpenClosed

variable {B : Type u} [Category.{v} B] {a : B}

/-- The objects of `B` and the image of the idempotent `p`, in the idempotent completion of `B`. -/
def WithImage.karoubi (p : a ⟶ a) (hp : p ≫ p = p) : Option B → Karoubi B
  | none => ⟨a, p, hp⟩
  | some b => (toKaroubi B).obj b

/-- The category `B` **with the image of an idempotent** `p : a ⟶ a` adjoined.  Its objects are the
objects `some b` of `B` and one more object `none`, the image of `p`.  The morphisms from `c` to
the image are the morphisms `f : c ⟶ a` with `f ≫ p = f`, and the morphisms from the image to `c`
are the morphisms `f : a ⟶ c` with `p ≫ f = f`.

See more: moore-segal-dbranes-ktheory-2d-tft p.13 -/
abbrev WithImage (p : a ⟶ a) (hp : p ≫ p = p) : Type u :=
  InducedCategory (Karoubi B) (WithImage.karoubi p hp)

variable {p : a ⟶ a} {hp : p ≫ p = p}

namespace WithImage

private theorem hom_ext {x y : WithImage p hp} {f g : x ⟶ y} (h : f.hom.f = g.hom.f) : f = g :=
  InducedCategory.hom_ext (Karoubi.hom_ext _ _ h)

variable {k : Type u₁} [Field k] [Preadditive B] [Linear k B]

instance : Linear k (WithImage p hp) :=
  letI := Karoubi.linear k (C := B)
  inferInstance

/-- The morphism of `B` that underlies a morphism of `WithImage p hp`. -/
def underlying (x y : WithImage p hp) :
    (x ⟶ y) →ₗ[k] ((karoubi p hp x).X ⟶ (karoubi p hp y).X) where
  toFun f := f.hom.f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The morphism of `WithImage p hp` that a morphism `f` of `B` induces: if `q` and `r` are the
projections onto the source and the target, this is `q ≫ f ≫ r`. -/
def induced (x y : WithImage p hp) : ((karoubi p hp x).X ⟶ (karoubi p hp y).X) →ₗ[k] (x ⟶ y) where
  toFun f := ⟨⟨(karoubi p hp x).p ≫ f ≫ (karoubi p hp y).p, by simp⟩⟩
  map_add' f g := hom_ext <| (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ f g _)).trans
    (Preadditive.comp_add ..)
  map_smul' r f := hom_ext <| (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ r f _)).trans
    (Linear.comp_smul ..)

variable {C : CommFrobeniusAlgebra.{u₁, w} k} (T : BoundaryTheory C B)

private theorem p_toEnd_p (x : WithImage p hp) (c : C) :
    (karoubi p hp x).p ≫ T.toEnd _ c ≫ (karoubi p hp x).p = T.toEnd _ c ≫ (karoubi p hp x).p := by
  rw [T.central, Karoubi.idem_assoc]

private theorem boundaryTrace_induced {x y : WithImage p hp} (ψ : x ⟶ y)
    (φ : (karoubi p hp y).X ⟶ (karoubi p hp x).X) :
    T.boundaryTrace _ (ψ.hom.f ≫ (induced (k := k) y x φ).hom.f) =
      T.boundaryTrace _ (ψ.hom.f ≫ φ) := by
  change T.boundaryTrace _ (ψ.hom.f ≫ (karoubi p hp y).p ≫ φ ≫ (karoubi p hp x).p) = _
  rw [Karoubi.comp_p_assoc, ← Category.assoc, T.boundaryTrace_comm, Karoubi.p_comp_assoc]

include T in
private theorem trace_sandwich {x y : WithImage p hp} [FiniteDimensional k (x ⟶ y)]
    (ψ : x ⟶ x) (χ : y ⟶ y) :
    LinearMap.trace k _ (sandwich ψ χ) = LinearMap.trace k _ (sandwich ψ.hom.f χ.hom.f) := by
  have := T.finite (karoubi p hp x).X (karoubi p hp y).X
  convert LinearMap.trace_comp_comm' (R := k) (underlying x y)
    (induced x y ∘ₗ sandwich ψ.hom.f χ.hom.f) using 2
  · refine LinearMap.ext fun φ => hom_ext ?_
    change ψ.hom.f ≫ φ.hom.f ≫ χ.hom.f =
      (karoubi p hp x).p ≫ (ψ.hom.f ≫ φ.hom.f ≫ χ.hom.f) ≫ (karoubi p hp y).p
    simp
  · refine LinearMap.ext fun φ => ?_
    change ψ.hom.f ≫ φ ≫ χ.hom.f =
      (karoubi p hp x).p ≫ (ψ.hom.f ≫ φ ≫ χ.hom.f) ≫ (karoubi p hp y).p
    simp

end WithImage

variable {k : Type u₁} [Field k] [Preadditive B] [Linear k B] {C : CommFrobeniusAlgebra.{u₁, w} k}

open WithImage in
/-- The theory `T` with the **image of an idempotent** `p : a ⟶ a` **adjoined** to its boundary
conditions.  The trace of an endomorphism of the image is its trace as an endomorphism of `a`, a
closed state acts on the image as it acts on `a`, and the open-to-closed map of the image is the
restriction of that of `a`.

See more: moore-segal-dbranes-ktheory-2d-tft p.13 -/
def adjoinImage (T : BoundaryTheory C B) (p : a ⟶ a) (hp : p ≫ p = p) :
    BoundaryTheory C (WithImage p hp) where
  finite x y :=
    have := T.finite (karoubi p hp x).X (karoubi p hp y).X
    FiniteDimensional.of_injective (underlying (k := k) x y) fun _ _ => hom_ext
  boundaryTrace x := T.boundaryTrace _ ∘ₗ underlying x x
  boundaryTrace_comm _ _ ψ φ := T.boundaryTrace_comm _ _ ψ.hom.f φ.hom.f
  nondegenerate _ _ ψ h := hom_ext <| T.nondegenerate _ _ _ fun φ =>
    (boundaryTrace_induced T ψ φ).symm.trans (h _)
  toEnd x := AlgHom.ofLinearMap (induced x x ∘ₗ (T.toEnd _).toLinearMap)
    (hom_ext <| (p_toEnd_p T x 1).trans <| by
      rw [map_one]
      exact Category.id_comp _)
    fun c d => hom_ext <| (p_toEnd_p T x (c * d)).trans <| by
      rw [map_mul]
      change (T.toEnd _ d ≫ T.toEnd _ c) ≫ (karoubi p hp x).p =
        ((karoubi p hp x).p ≫ T.toEnd _ d ≫ (karoubi p hp x).p) ≫
          (karoubi p hp x).p ≫ T.toEnd _ c ≫ (karoubi p hp x).p
      rw [p_toEnd_p, p_toEnd_p, Category.assoc, Category.assoc, p_toEnd_p]
  central x y c ψ := hom_ext <| by
    change ((karoubi p hp x).p ≫ T.toEnd _ c ≫ (karoubi p hp x).p) ≫ ψ.hom.f =
      ψ.hom.f ≫ (karoubi p hp y).p ≫ T.toEnd _ c ≫ (karoubi p hp y).p
    rw [p_toEnd_p, p_toEnd_p, Category.assoc, Karoubi.p_comp, T.central, T.central,
      Karoubi.comp_p_assoc]
  adjoint x := T.adjoint _ ∘ₗ underlying x x
  adjoint_spec _ ψ _ := (T.adjoint_spec _ _ _).trans (boundaryTrace_induced T ψ _).symm
  cardy x y n e e' h ψ := by
    have := Module.Finite.of_basis e
    refine hom_ext <| sub_eq_zero.1 <| T.nondegenerate _ _ _ fun φ => ?_
    rw [Preadditive.sub_comp, map_sub, sub_eq_zero]
    let χ := induced (k := k) y y φ
    calc T.boundaryTrace _ ((∑ μ, e' μ ≫ ψ ≫ e μ).hom.f ≫ φ)
      _ = (T.boundaryTrace _ ∘ₗ underlying y y) ((∑ μ, e' μ ≫ ψ ≫ e μ) ≫ χ) :=
        (boundaryTrace_induced T _ φ).symm
      _ = LinearMap.trace k _ (sandwich ψ χ) := sum_boundaryTrace _ e e' h ψ χ
      _ = LinearMap.trace k _ (sandwich ψ.hom.f χ.hom.f) := trace_sandwich T ψ χ
      _ = T.boundaryTrace _ (T.toEnd _ (T.adjoint _ ψ.hom.f) ≫ χ.hom.f) :=
        (boundaryTrace_toEnd_adjoint T ψ.hom.f χ.hom.f).symm
      _ = T.boundaryTrace _ (((karoubi p hp y).p ≫ T.toEnd _ (T.adjoint _ ψ.hom.f) ≫
          (karoubi p hp y).p) ≫ χ.hom.f) := by
        rw [p_toEnd_p, Category.assoc, Karoubi.p_comp]
      _ = _ := boundaryTrace_induced T (induced (k := k) y y _) φ

end Published3.OpenClosed
