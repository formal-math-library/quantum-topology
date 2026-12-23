/-
Tests for the object of the simplicial set of locally presentable linear categories that a
category is.
-/
import Canon.PrTensor.OperadObject
import Canon.PrTensor.Operad.Sanity
import Canon.Lemmas.PrOperad.Object
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.Twist
import Mathlib.Data.Complex.Basic

/-!
# Tests for `PrOp.pt`

* the object of a category is the vertex that stands for the family with this one member;
  distinct categories give distinct objects;
* the objects of the categories are exactly the vertices of `PrOp k` over the pointed set
  `⟨1⟩`; the vertices of the families with no member and with two members are not objects of
  categories;
* the edges from the object of `C` to the object of `D` over the degenerate edge at `⟨1⟩` are
  the edges of the additive, linear and cocontinuous functors from `C` to `D`, one for each
  functor; the restriction of scalars from modules over an algebra to vector spaces gives such
  an edge;
* the edge of the tensor product of modules goes from the vertex of the family of two copies
  of the category of modules to the object of the category of modules;
* the whole linear structure is remembered: the conjugate of the category of complex vector
  spaces, on the same underlying category, is another object, and no edge between the two
  objects has the identity as its functor; neither has a constant functor at a nonzero module;
* the degenerate edge at an object is the identity functor, 2-simplices between objects are
  composites up to natural isomorphism, in particular homotopic edges are isomorphic functors;
* the edges from the vertex of the empty family to the object of `D` are the objects of `D`,
  those from the vertex of a pair over the fold map are functors of two variables, cocontinuous
  and linear in each, and the first projection of a pair is none of them.
-/

namespace PrTensor

namespace OperadObjectSanity

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

open PrOp PrOp.Fam OperadSanity

variable {k : Type w} [CommRing k]

/-- The object of a category `C` is a simplicial functor from the simplicial category of the
ordered set with one element, and its value at this element is the family with the one member
`C`. -/
theorem pt_obj (C : Pr.{w, w, w+1} k) : (pt C).obj ⟨0⟩ = ⟨1, fun _ => C⟩ :=
  rfl

/-- Distinct categories give distinct objects of `PrOp k`. -/
theorem injective_pt : Function.Injective (pt : Pr.{w, w, w+1} k → (PrOp.{w} k) _⦋0⦌) :=
  pt_injective

/-- The structure map sends the object of a category to the pointed set `⟨1⟩`. -/
theorem proj_app_pt (C : Pr.{w, w, w+1} k) : (proj k).app _ (pt C) = InfinityCat.NFin.pt 1 :=
  PrOp.proj_app_pt C

/-- The vertices of `PrOp k` over the pointed set `⟨1⟩` are the objects of the locally
presentable linear categories. -/
theorem proj_app_eq_pt_iff (v : (PrOp.{w} k) _⦋0⦌) :
    (proj k).app _ v = InfinityCat.NFin.pt 1 ↔ ∃ C : Pr.{w, w, w+1} k, v = pt C :=
  ⟨exists_eq_pt_of_proj_app_eq v, fun ⟨C, hC⟩ => hC ▸ PrOp.proj_app_pt C⟩

/-- The vertex of a family of two categories is not the object of a category. -/
theorem vertex_pair_ne_pt (A B C : Pr.{w, w, w+1} k) : vertex (Fam.pair A B) ≠ pt C := fun h =>
  absurd (show (2 : ℕ) = 1 from congrArg (fun X : PrOp.Fam.{w} k => X.1) (vertex_injective h))
    (by decide)

/-- The vertex of the empty family is not the object of a category. -/
theorem vertex_empty_ne_pt (C : Pr.{w, w, w+1} k) : vertex (Fam.empty k) ≠ pt C := fun h =>
  absurd (show (0 : ℕ) = 1 from congrArg (fun X : PrOp.Fam.{w} k => X.1) (vertex_injective h))
    (by decide)

/-- The edge of an additive, linear and cocontinuous functor from `C` to `D` goes from the
object of `C` to the object of `D` and lies over the degenerate edge at the pointed set
`⟨1⟩`. -/
theorem δ_proj_app_edge_ofFunctor {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    (PrOp.{w} k).δ 1 (edge (Hom.ofFunctor F hF)) = pt C ∧
      (PrOp.{w} k).δ 0 (edge (Hom.ofFunctor F hF)) = pt D ∧
        (proj k).app (op ⦋1⦌) (edge (Hom.ofFunctor F hF)) =
          (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1) :=
  PrOp.δ_proj_app_edge_ofFunctor F hF

/-- An edge of `PrOp k` from the object of `C` to the object of `D` that lies over the
degenerate edge at the pointed set `⟨1⟩` is the edge of an additive, linear and cocontinuous
functor from `C` to `D`. -/
theorem exists_edge_ofFunctor_eq {C D : Pr.{w, w, w+1} k} (E : (PrOp.{w} k) _⦋1⦌)
    (h₁ : (PrOp.{w} k).δ 1 E = pt C) (h₀ : (PrOp.{w} k).δ 0 E = pt D)
    (hE : (proj k).app (op ⦋1⦌) E = (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1)) :
    ∃ (F : C.carrier ⥤ D.carrier)
      (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F),
      E = edge (Hom.ofFunctor F hF) :=
  PrOp.exists_edge_ofFunctor_eq E h₁ h₀ hE

/-- Distinct additive, linear and cocontinuous functors give distinct edges. -/
theorem edge_ofFunctor_injective {C D : Pr.{w, w, w+1} k} {F G : C.carrier ⥤ D.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G)
    (h : edge (Hom.ofFunctor F hF) = edge (Hom.ofFunctor G hG)) : F = G :=
  congrArg Hom.toFunctor (edge_injective h)

/-- For an algebra `A` over a field `K`, the restriction of scalars gives an edge of `PrOp K`
from the object of the category of `A`-modules to the object of the category of vector
spaces. -/
theorem δ_edge_forgetHom (K : Type w) [Field K] (A : Type w) [Ring A] [Algebra K A] :
    (PrOp.{w} K).δ 1 (edge (forgetHom K A)) = pt (moduleCat K A) ∧
      (PrOp.{w} K).δ 0 (edge (forgetHom K A)) = pt (vect K) :=
  ⟨δ_one_edge _, δ_zero_edge _⟩

/-- The edge of the tensor product of modules goes from the vertex of the family of two copies
of the category of modules to the object of the category of modules. -/
theorem δ_edge_tensorHom :
    (PrOp.{w} k).δ 1 (edge (tensorHom k)) = vertex (Fam.pair (vect k) (vect k)) ∧
      (PrOp.{w} k).δ 0 (edge (tensorHom k)) = pt (vect k) :=
  ⟨δ_one_edge _, δ_zero_edge _⟩

/-- The vertex of a family of three categories is not the object of a category. -/
theorem vertex_triple_ne_pt (A B C D : Pr.{w, w, w+1} k) :
    vertex (Fam.triple A B C) ≠ pt D := fun h =>
  absurd (show (3 : ℕ) = 1 from congrArg (fun X : PrOp.Fam.{w} k => X.1) (vertex_injective h))
    (by decide)

/-! ### The linear structure is part of the object -/

/-- The category of complex vector spaces with the conjugate action of the scalars. -/
noncomputable abbrev conjVect : Pr.{0, 0, 1} ℂ :=
  twistLinear (starRingEnd ℂ) (vect ℂ)

/-- Conjugation moves the action of `i` on the identity of the line. -/
theorem conj_I_smul_ne :
    starRingEnd ℂ Complex.I • 𝟙 (ModuleCat.of ℂ ℂ) ≠ Complex.I • 𝟙 (ModuleCat.of ℂ ℂ) := by
  intro h
  have h₁ : starRingEnd ℂ Complex.I • (1 : ℂ) = Complex.I • (1 : ℂ) :=
    congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h
  have h₂ := congrArg Complex.im h₁
  norm_num at h₂

/-- Complex vector spaces and their conjugate, which have the same underlying category, are
different objects of `PrOp ℂ`. -/
theorem pt_conjVect_ne : pt conjVect ≠ pt (vect ℂ) := fun h =>
  twistLinear_ne (starRingEnd ℂ) (vect ℂ) (X := ModuleCat.of ℂ ℂ) (Y := ModuleCat.of ℂ ℂ)
    (𝟙 _) conj_I_smul_ne (pt_injective h)

/-- No edge from the object of complex vector spaces to that of their conjugate, over the
identity of `⟨1⟩`, has the identity of the underlying category as its functor. -/
theorem not_exists_edge_id_conjVect :
    ¬ ∃ f : Fam.single (vect ℂ) ⟶ Fam.single conjVect,
      (proj ℂ).app (op ⦋1⦌) (edge f) =
          (InfinityCat.NFin.{2}).σ 0 (InfinityCat.NFin.pt 1) ∧
        Hom.toFunctor f = 𝟭 (ModuleCat.{0} ℂ) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨F, hF, hfF⟩ :=
    PrOp.exists_edge_ofFunctor_eq (edge f) (δ_one_edge f) (δ_zero_edge f) hf
  obtain rfl : F = 𝟭 (ModuleCat.{0} ℂ) := by
    rw [← h, edge_injective hfF]
    rfl
  exact not_linear_id_twistLinear (starRingEnd ℂ) (vect ℂ) (X := ModuleCat.of ℂ ℂ)
    (Y := ModuleCat.of ℂ ℂ) (𝟙 _) conj_I_smul_ne hF.2.1

/-- Over a nonzero ring, a constant functor at the free module of rank one, which is not
additive, is the functor of no edge between two copies of the object of modules over the
identity of `⟨1⟩`. -/
theorem not_exists_edge_const [Nontrivial k] :
    ¬ ∃ f : Fam.single (vect k) ⟶ Fam.single (vect k),
      (proj k).app (op ⦋1⦌) (edge f) =
          (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1) ∧
        Hom.toFunctor f =
          (Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨F, hF, hfF⟩ :=
    PrOp.exists_edge_ofFunctor_eq (edge f) (δ_one_edge f) (δ_zero_edge f) hf
  have hadd : (Hom.toFunctor f).Additive := by
    rw [edge_injective hfF]
    exact hF.1
  rw [h] at hadd
  have h0 : 𝟙 (ModuleCat.of k k) = 0 :=
    ((Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k)).map_zero
      (ModuleCat.of k k) (ModuleCat.of k k)
  exact one_ne_zero (congrArg (fun g => g.hom (1 : k)) h0)

/-! ### Degenerate edges and 2-simplices between objects -/

/-- The degenerate edge at the object of `C` is the edge of the identity functor. -/
theorem σ_pt (C : Pr.{w, w, w+1} k) :
    ∃ hF : (𝟭 C.carrier).Additive ∧ (𝟭 C.carrier).Linear k ∧
        PreservesColimitsOfSize.{w, w} (𝟭 C.carrier),
      (PrOp.{w} k).σ 0 (pt C) = edge (Hom.ofFunctor (𝟭 C.carrier) hF) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, by
    rw [Hom.ofFunctor_id, pt_eq_vertex, σ_zero_vertex]⟩

/-- Between three objects there is a 2-simplex with the edges of `F`, `G` and `H` exactly when
`H` is isomorphic to the composite of `F` and `G`. -/
theorem exists_two_simplex_ofFunctor_iff {C D E : Pr.{w, w, w+1} k}
    {F : C.carrier ⥤ D.carrier} {G : D.carrier ⥤ E.carrier} {H : C.carrier ⥤ E.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G)
    (hH : H.Additive ∧ H.Linear k ∧ PreservesColimitsOfSize.{w, w} H) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge (Hom.ofFunctor F hF) ∧
        (PrOp.{w} k).δ 0 σ = edge (Hom.ofFunctor G hG) ∧
          (PrOp.{w} k).δ 1 σ = edge (Hom.ofFunctor H hH)) ↔
      Nonempty (H ≅ F ⋙ G) := by
  rw [PrOp.exists_two_simplex_iff_comp]
  constructor
  · rintro ⟨-, ⟨e⟩⟩
    exact ⟨Functor.isoWhiskerLeft
      (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (Fam.single C).total)
      (Functor.isoWhiskerRight e (Pi.eval (fun _ : Fin 1 => E.carrier) 0))⟩
  · rintro ⟨e⟩
    exact ⟨funext fun i => congrArg some (Subsingleton.elim _ _),
      ⟨NatIso.ofComponents (fun x => Pi.isoMk fun _ : Fin 1 => e.app (x 0))
        fun g => funext fun _ => e.hom.naturality (g 0)⟩⟩

/-- Two edges between the same objects over the identity of `⟨1⟩` are homotopic exactly when
their functors are naturally isomorphic. -/
theorem exists_two_simplex_homotopic_iff {C D : Pr.{w, w, w+1} k}
    {F G : C.carrier ⥤ D.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 0 σ = (PrOp.{w} k).σ 0 (pt D) ∧
        (PrOp.{w} k).δ 1 σ = edge (Hom.ofFunctor F hF) ∧
          (PrOp.{w} k).δ 2 σ = edge (Hom.ofFunctor G hG)) ↔
      Nonempty (F ≅ G) := by
  rw [pt_eq_vertex, σ_zero_vertex, PrOp.exists_two_simplex_iff]
  constructor
  · rintro ⟨-, ⟨e⟩⟩
    exact ⟨Functor.isoWhiskerLeft
      (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (Fam.single C).total)
      (Functor.isoWhiskerRight e (Pi.eval (fun _ : Fin 1 => D.carrier) 0))⟩
  · rintro ⟨e⟩
    exact ⟨rfl, ⟨NatIso.ofComponents (fun x => Pi.isoMk fun _ : Fin 1 => e.app (x 0))
      fun g => funext fun _ => e.hom.naturality (g 0)⟩⟩

/-! ### Edges of several variables into an object -/

/-- The edges from the vertex of the empty family to the object of `D` are the objects of
`D`, one edge for each. -/
theorem existsUnique_edge_ofObj_eq {D : Pr.{w, w, w+1} k} (E : (PrOp.{w} k) _⦋1⦌)
    (h₁ : (PrOp.{w} k).δ 1 E = vertex (Fam.empty k)) (h₀ : (PrOp.{w} k).δ 0 E = pt D) :
    ∃! d : D.carrier, edge (Hom.ofObj d) = E := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), edge f = E :=
    ⟨_, _, hom E, edge_hom E⟩
  rw [δ_one_edge] at h₁
  rw [δ_zero_edge] at h₀
  obtain rfl := vertex_injective h₁
  obtain rfl := vertex_injective (h₀.trans (pt_eq_vertex D))
  refine ⟨Hom.toObj f, congrArg edge (Hom.ofObj_toObj f), fun d hd => ?_⟩
  exact (congrArg Hom.toObj (edge_injective hd) : _)

/-- An edge from the vertex of the family of `A` and `B` to the object of `D` over the fold
map has a functor of two variables that is additive, linear and cocontinuous in each
variable. -/
theorem exists_toBifunctor_of_fold {A B D : Pr.{w, w, w+1} k} (E : (PrOp.{w} k) _⦋1⦌)
    (h₁ : (PrOp.{w} k).δ 1 E = vertex (Fam.pair A B)) (h₀ : (PrOp.{w} k).δ 0 E = pt D)
    (hE : (proj k).app (op ⦋1⦌) E = (InfinityCat.NFin.fold 2).edge) :
    ∃ f : Fam.pair A B ⟶ Fam.single D, edge f = E ∧
      (∀ a, ((Hom.toBifunctor f).obj a).Additive ∧ ((Hom.toBifunctor f).obj a).Linear k ∧
        PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).obj a)) ∧
      ∀ b, ((Hom.toBifunctor f).flip.obj b).Additive ∧
        ((Hom.toBifunctor f).flip.obj b).Linear k ∧
          PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).flip.obj b) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), edge f = E :=
    ⟨_, _, hom E, edge_hom E⟩
  rw [δ_one_edge] at h₁
  rw [δ_zero_edge] at h₀
  obtain rfl := vertex_injective h₁
  obtain rfl := vertex_injective (h₀.trans (pt_eq_vertex D))
  rw [PrOp.proj_app_edge] at hE
  have hi : Hom.index f = InfinityCat.FinPtd.fold.{w + 2} 2 :=
    CoherentNerve.hom_eq_of_sigma_mk_eq (E := InfinityCat.FinPtd.{w + 2})
      (A := InfinityCat.FinPtd.of 2) (B := InfinityCat.FinPtd.of 1) (f := Hom.index f)
      (g := InfinityCat.FinPtd.fold.{w + 2} 2) (congrArg
        (fun F : ComposableArrows InfinityCat.FinPtd.{w + 2} 1 =>
          (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
            Σ A B : InfinityCat.FinPtd.{w + 2}, A ⟶ B)) hE)
  exact ⟨f, rfl,
    Hom.additive_linear_preservesColimits_toBifunctor f fun i => congrFun hi i⟩

/-- Over a nonzero ring, no edge from the vertex of two copies of the category of modules to
its object over the fold map has the first projection as its functor of two variables: this
is not additive in the second variable. -/
theorem not_exists_edge_fst [Nontrivial k] :
    ¬ ∃ f : Fam.pair (vect k) (vect k) ⟶ Fam.single (vect k),
      (proj k).app (op ⦋1⦌) (edge f) = (InfinityCat.NFin.fold 2).edge ∧
        Hom.toBifunctor f = Functor.const (ModuleCat.{w} k) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨g, hg, hl, -⟩ :=
    exists_toBifunctor_of_fold (edge f) (δ_one_edge f) (δ_zero_edge f) hf
  have hadd := (hl (ModuleCat.of k k)).1
  rw [edge_injective hg, h] at hadd
  have h0 : 𝟙 (ModuleCat.of k k) = 0 :=
    ((Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k)).map_zero
      (ModuleCat.of k k) (ModuleCat.of k k)
  exact one_ne_zero (congrArg (fun g => g.hom (1 : k)) h0)

end OperadObjectSanity

end PrTensor
