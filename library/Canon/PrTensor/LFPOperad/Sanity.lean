/-
Tests for the ∞-operad of locally finitely presentable linear categories.
-/
import Canon.PrTensor.LFPOperad
import Canon.PrTensor.OperadObject
import Canon.PrTensor.Operad.Sanity
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.Lemmas.PrOperad.CompactModules
import Canon.Lemmas.PrOperad.DyadicLocal
import Canon.Lemmas.PrOperad.LFP
import Canon.Lemmas.PrOperad.Object

/-!
# Tests for `LFPOp`

* the vertices of `LFPOp k` are the families of locally finitely presentable categories: the
  category of modules over `k`, the empty family and the family of two copies of the category
  of modules are vertices; a locally presentable category of abelian groups that is not
  locally finitely presentable is not;
* the vertices over the pointed set `⟨1⟩` are the objects of the locally finitely presentable
  categories;
* the edges are the compact morphisms between such families: from the empty family to `C` the
  compact objects of `C` (the ring is one, the free module of infinite rank is none), from `C`
  to `D` the compact cocontinuous linear functors (the tensor product with this free module is
  none), from `(A, B)` to `D` the functors of two variables that send two compact objects to a
  compact object (the tensor product of vector spaces is one);
* a simplex lies in `LFPOp k` exactly when its edges do, a 2-simplex when its first and its last
  edge do; so composites of edges of `LFPOp k` are in `LFPOp k`, and the tensor product of
  vector spaces is a universal edge of `LFPOp K`;
* over the degenerate edge at `⟨1⟩`, the edges between two objects of the 2-category
  `CategoryTheory.LFPCat k` are exactly its morphisms, and two of them are homotopic exactly
  when they are naturally isomorphic.
-/

namespace PrTensor

namespace LFPOperadSanity

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

open PrOp PrOp.Fam OperadSanity

variable {k : Type w} [CommRing k]

/-! ### Vertices -/

/-- The vertex of a family lies in `LFPOp k` if and only if the categories of the family are
locally finitely presentable. -/
theorem vertex_mem_iff (X : PrOp.Fam.{w} k) :
    vertex X ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ↔
      ∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i) :=
  vertex_mem_LFPOp_iff X

/-- The object of a category lies in `LFPOp k` if and only if the category is locally finitely
presentable. -/
theorem pt_mem_iff (C : Pr.{w, w, w+1} k) :
    pt C ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ↔ IsLocallyFinitelyPresentable.{w} C.carrier :=
  pt_mem_LFPOp_iff C

/-- The category of modules over `k` is an object of `LFPOp k`. -/
theorem pt_vect_mem (k : Type w) [CommRing k] : pt (vect k) ∈ (LFPOp.{w} k).obj (op ⦋0⦌) :=
  (pt_mem_LFPOp_iff (vect k)).2 (isLocallyFinitelyPresentable_moduleCat k)

/-- The empty family is a vertex of `LFPOp k`. -/
theorem vertex_empty_mem (k : Type w) [CommRing k] :
    vertex (Fam.empty k) ∈ (LFPOp.{w} k).obj (op ⦋0⦌) :=
  (vertex_mem_LFPOp_iff _).2 fun i => i.elim0

/-- The family of two copies of the category of modules over `k` is a vertex of `LFPOp k`. -/
theorem vertex_pair_vect_mem (k : Type w) [CommRing k] :
    vertex (Fam.pair (vect k) (vect k)) ∈ (LFPOp.{w} k).obj (op ⦋0⦌) := by
  refine (vertex_mem_LFPOp_iff _).2 fun i => ?_
  fin_cases i
  · exact isLocallyFinitelyPresentable_moduleCat k
  · exact isLocallyFinitelyPresentable_moduleCat k

/-- The category of the abelian groups `M` such that every morphism to `M` from the group of
the rational numbers whose denominator is a power of `2` is zero, a full subcategory of the
category of abelian groups, as a locally presentable `ℤ`-linear category. -/
noncomputable abbrev dyadicLocal : Pr.{0, 0, 1} ℤ where
  carrier := DyadicLocal.zeroDyadic.isLocal.FullSubcategory
  isLocallyPresentable := DyadicLocal.isLocallyPresentable_isLocal

/-- The locally presentable category `dyadicLocal` is not an object of `LFPOp ℤ`: it is not
locally finitely presentable. -/
theorem pt_dyadicLocal_not_mem : pt dyadicLocal ∉ (LFPOp.{0} ℤ).obj (op ⦋0⦌) :=
  fun h => DyadicLocal.not_isLocallyFinitelyPresentable_isLocal ((pt_mem_LFPOp_iff _).1 h)

/-- The vertices of `LFPOp k` over the pointed set `⟨1⟩`, for the restriction of the structure
map of `PrOp k`, are the objects of the locally finitely presentable categories. -/
theorem ι_proj_app_eq_pt_one_iff (v : (LFPOp.{w} k : SSet.{w+2}) _⦋0⦌) :
    ((LFPOp.{w} k).ι ≫ proj k).app _ v = InfinityCat.NFin.pt 1 ↔
      ∃ C : Pr.{w, w, w+1} k, IsLocallyFinitelyPresentable.{w} C.carrier ∧ v.1 = pt C :=
  ⟨fun h => exists_eq_pt_of_mem_LFPOp v.1 v.2 h, fun ⟨C, _, hC⟩ =>
    (congrArg ((proj k).app _) hC).trans (PrOp.proj_app_pt C)⟩

/-! ### Edges -/

/-- The edge of a morphism of families lies in `LFPOp k` if and only if the categories of its
source and of its target are locally finitely presentable and it sends families of compact
objects to families of compact objects. -/
theorem edge_mem_iff {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    edge f ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      (∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i)) ∧
        (∀ j, IsLocallyFinitelyPresentable.{w} (Y.cat j)) ∧
          ∀ x : X.total, (∀ i, IsFinitelyPresentable.{w} (x i)) →
            ∀ j, IsFinitelyPresentable.{w} ((Hom.functor f).obj x j) :=
  edge_mem_LFPOp_iff f

/-- The edge of an object `d` of `D` from the empty family lies in `LFPOp k` if and only if `D`
is locally finitely presentable and `d` is compact. -/
theorem edge_ofObj_mem_iff {D : Pr.{w, w, w+1} k} (d : D.carrier) :
    edge (Hom.ofObj d) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      IsLocallyFinitelyPresentable.{w} D.carrier ∧ IsFinitelyPresentable.{w} d :=
  (edge_mem_LFPOp_iff _).trans
    ⟨fun h => ⟨h.2.1 (0 : Fin 1), (Hom.isCompact_ofObj_iff d).1 h.2.2⟩,
      fun h => ⟨fun i => i.elim0, fun _ => h.1, (Hom.isCompact_ofObj_iff d).2 h.2⟩⟩

/-- The ring gives an edge from the empty family to the category of modules: it is compact, as
the monoidal unit has to be. -/
theorem edge_ofObj_self_mem (k : Type w) [CommRing k] :
    edge (Hom.ofObj (ModuleCat.of k k) : Fam.empty k ⟶ Fam.single (vect k)) ∈
      (LFPOp.{w} k).obj (op ⦋1⦌) :=
  (edge_ofObj_mem_iff _).2
    ⟨isLocallyFinitelyPresentable_moduleCat k, PrTensorLemmas.isFinitelyPresentable_regular k⟩

/-- Over a nonzero ring, the free module of countably infinite rank gives no edge of `LFPOp k`
from the empty family to the category of modules: it is not compact. -/
theorem edge_ofObj_finsupp_not_mem (k : Type w) [CommRing k] [Nontrivial k] :
    edge (Hom.ofObj (ModuleCat.of k (ℕ →₀ k)) : Fam.empty k ⟶ Fam.single (vect k)) ∉
      (LFPOp.{w} k).obj (op ⦋1⦌) :=
  fun h => not_isFinitelyPresentable_finsupp_nat k ((edge_ofObj_mem_iff _).1 h).2

/-- The edge of a functor of two variables lies in `LFPOp k` if and only if the three categories
are locally finitely presentable and it sends two compact objects to a compact object. -/
theorem edge_ofBifunctor_mem_iff {A B D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (h₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (h₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a)) :
    edge (Hom.ofBifunctor T h₁ h₂) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      (IsLocallyFinitelyPresentable.{w} A.carrier ∧ IsLocallyFinitelyPresentable.{w} B.carrier ∧
          IsLocallyFinitelyPresentable.{w} D.carrier) ∧
        ∀ a b, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
          IsFinitelyPresentable.{w} ((T.obj a).obj b) :=
  (edge_mem_LFPOp_iff _).trans
    ⟨fun h => ⟨⟨h.1 (0 : Fin 2), h.1 (1 : Fin 2), h.2.1 (0 : Fin 1)⟩,
        (Hom.isCompact_ofBifunctor_iff T h₁ h₂).1 h.2.2⟩,
      fun h => ⟨fun i => (Fin.forall_fin_two.2 ⟨h.1.1, h.1.2.1⟩ :
          ∀ i : Fin 2, IsLocallyFinitelyPresentable.{w} ((Fam.pair A B).cat i)) i,
        fun _ => h.1.2.2, (Hom.isCompact_ofBifunctor_iff T h₁ h₂).2 h.2⟩⟩

/-- Over a field, the tensor product of vector spaces gives an edge of `LFPOp K` from the family
of two copies of the category of vector spaces to this category. -/
theorem edge_tensorHom_mem (K : Type w) [Field K] :
    edge (tensorHom K) ∈ (LFPOp.{w} K).obj (op ⦋1⦌) :=
  (edge_ofBifunctor_mem_iff _ _ _).2 ⟨⟨isLocallyFinitelyPresentable_moduleCat K,
    isLocallyFinitelyPresentable_moduleCat K, isLocallyFinitelyPresentable_moduleCat K⟩,
    fun a b => isFinitelyPresentable_tensorObj a b⟩

/-- No object of the category `dyadicLocal` gives an edge of `LFPOp ℤ`. -/
theorem edge_ofObj_dyadicLocal_not_mem (d : dyadicLocal.carrier) :
    edge (Hom.ofObj d) ∉ (LFPOp.{0} ℤ).obj (op ⦋1⦌) :=
  fun h => DyadicLocal.not_isLocallyFinitelyPresentable_isLocal (((edge_mem_LFPOp_iff _).1 h).2.1 0)

/-- The edge of an additive, linear and cocontinuous functor from `C` to `D` lies in `LFPOp k`
if and only if `C` and `D` are locally finitely presentable and the functor is compact. -/
theorem edge_ofFunctor_mem_iff {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    edge (Hom.ofFunctor F hF) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      (IsLocallyFinitelyPresentable.{w} C.carrier ∧ IsLocallyFinitelyPresentable.{w} D.carrier) ∧
        Functor.IsCompact.{w} F :=
  (edge_mem_LFPOp_iff _).trans
    ⟨fun h => ⟨⟨h.1 0, h.2.1 0⟩, (Hom.isCompact_ofFunctor_iff F hF).1 h.2.2⟩,
      fun h => ⟨fun _ => h.1.1, fun _ => h.1.2, (Hom.isCompact_ofFunctor_iff F hF).2 h.2⟩⟩

/-! ### Simplices -/

/-- A simplex of `PrOp k` lies in `LFPOp k` if and only if all its edges do. -/
theorem mem_iff_forall_edge {d : SimplexCategoryᵒᵖ} (s : (PrOp.{w} k).obj d) :
    s ∈ (LFPOp.{w} k).obj d ↔
      ∀ e : ⦋1⦌ ⟶ d.unop, (PrOp.{w} k).map e.op s ∈ (LFPOp.{w} k).obj (op ⦋1⦌) :=
  mem_LFPOp_iff_forall_edge s

/-- A 2-simplex of `PrOp k` lies in `LFPOp k` if and only if its edges from the first vertex
to the second and from the second to the last do. -/
theorem two_simplex_mem_iff (σ : (PrOp.{w} k) _⦋2⦌) :
    σ ∈ (LFPOp.{w} k).obj (op ⦋2⦌) ↔
      (PrOp.{w} k).δ 2 σ ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ∧
        (PrOp.{w} k).δ 0 σ ∈ (LFPOp.{w} k).obj (op ⦋1⦌) :=
  mem_LFPOp_two_iff σ

/-- Two composable edges of `LFPOp k` and the edge of their composite are the edges of a
2-simplex of `LFPOp k`. -/
theorem exists_two_simplex_comp_mem {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : edge f ∈ (LFPOp.{w} k).obj (op ⦋1⦌)) (hg : edge g ∈ (LFPOp.{w} k).obj (op ⦋1⦌)) :
    ∃ σ ∈ (LFPOp.{w} k).obj (op ⦋2⦌), (PrOp.{w} k).δ 2 σ = edge f ∧
      (PrOp.{w} k).δ 0 σ = edge g ∧ (PrOp.{w} k).δ 1 σ = edge (f ≫ g) := by
  obtain ⟨σ, h2, h0, h1⟩ := PrOp.exists_two_simplex_comp f g
  exact ⟨σ, (mem_LFPOp_two_iff σ).2 ⟨h2 ▸ hf, h0 ▸ hg⟩, h2, h0, h1⟩

/-- The monoidal product of the category of vector spaces with itself in `LFP_K` is the tensor
product: every edge `g` of `LFPOp K` from the family of two copies of this category to a
category `D` over the fold map is the third edge of a 2-simplex of `LFPOp K` whose first edge is
the tensor product, the second being a compact functor from vector spaces to `D`. -/
theorem exists_two_simplex_tensorHom_mem {K : Type w} [Field K] {D : Pr.{w, w, w+1} K}
    (g : Fam.pair (vect K) (vect K) ⟶ Fam.single D) (hg : ∀ i, Hom.index g i = some 0)
    (hgm : edge g ∈ (LFPOp.{w} K).obj (op ⦋1⦌)) :
    ∃ σ ∈ (LFPOp.{w} K).obj (op ⦋2⦌),
      (PrOp.{w} K).δ 2 σ = edge (tensorHom K) ∧ (PrOp.{w} K).δ 1 σ = edge g := by
  have hT := edge_tensorHom_mem K
  obtain ⟨h, -, σ, h2, h0, h1⟩ := OperadSanity.exists_two_simplex_tensorHom g hg
  obtain ⟨-, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp (tensorHom K) h g).1 ⟨σ, h2, h0, h1⟩
  refine ⟨σ, (mem_LFPOp_two_iff σ).2 ⟨h2 ▸ hT, ?_⟩, h2, h1⟩
  obtain ⟨hX, hY, hc⟩ := (edge_mem_LFPOp_iff g).1 hgm
  have := Cardinal.fact_isRegular_aleph0.{w}
  rw [h0]
  refine (edge_mem_LFPOp_iff h).2 ⟨fun _ => isLocallyFinitelyPresentable_moduleCat K, hY,
    fun x hx j => ?_⟩
  let V : ModuleCat.{w} K := x (0 : Fin 1)
  let y : (Fam.pair (vect K) (vect K)).total :=
    Fin.cons (α := fun i : Fin 2 => (Fam.pair (vect K) (vect K)).cat i) V
      (Fin.cons (ModuleCat.of K K) fun i => i.elim0)
  have hy : ∀ i : Fin 2, IsFinitelyPresentable.{w} (y i) :=
    Fin.forall_fin_two.2 ⟨hx (0 : Fin 1), PrTensorLemmas.isFinitelyPresentable_regular K⟩
  have hgy := hc y hy j
  have hT' : IsFinitelyPresentable.{w}
      ((Hom.functor h).obj ((Hom.functor (tensorHom K)).obj y) j) :=
    isCardinalPresentable_of_iso (Pi.isoApp (e.app y) j) _
  have i₀ : (Hom.functor (tensorHom K)).obj y ≅ x :=
    Pi.isoMk fun l => by
      obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) l 0
      exact ρ_ V
  exact isCardinalPresentable_of_iso (Pi.isoApp ((Hom.functor h).mapIso i₀) j) _

/-! ### The 2-category of locally finitely presentable categories and compact functors -/

/-- The locally presentable `k`-linear category that underlies an object of the 2-category
`CategoryTheory.LFPCat k` of locally finitely presentable `k`-linear categories, cocontinuous
linear functors that preserve compact objects, and natural transformations. -/
def ofLFPCat (C : LFPCat.{w, w, w + 1} k) : Pr.{w, w, w+1} k where
  carrier := C.carrier
  isLocallyPresentable :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, C.isLocallyFinitelyPresentable⟩

/-- The objects of the 2-category `CategoryTheory.LFPCat k` are objects of `LFPOp k`. -/
theorem pt_ofLFPCat_mem (C : LFPCat.{w, w, w + 1} k) :
    pt (ofLFPCat C) ∈ (LFPOp.{w} k).obj (op ⦋0⦌) :=
  (pt_mem_LFPOp_iff _).2 C.isLocallyFinitelyPresentable

/-- Every vertex of `LFPOp k` over the pointed set `⟨1⟩` is an object of the 2-category
`CategoryTheory.LFPCat k`. -/
theorem exists_eq_pt_ofLFPCat (v : (PrOp.{w} k) _⦋0⦌) (hv : v ∈ (LFPOp.{w} k).obj (op ⦋0⦌))
    (h : (proj k).app _ v = InfinityCat.NFin.pt 1) :
    ∃ C : LFPCat.{w, w, w + 1} k, v = pt (ofLFPCat C) := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_pt_of_mem_LFPOp v hv h
  exact ⟨{ carrier := C.carrier }, rfl⟩

/-- The edges of `LFPOp k` between two objects of the 2-category `CategoryTheory.LFPCat k` over
the degenerate edge at `⟨1⟩` are the morphisms of this 2-category: each is the edge of one of
them, and the edge of each of them lies in `LFPOp k`. -/
theorem mem_iff_exists_hom {C D : LFPCat.{w, w, w + 1} k} (E : (PrOp.{w} k) _⦋1⦌)
    (h₁ : (PrOp.{w} k).δ 1 E = pt (ofLFPCat C)) (h₀ : (PrOp.{w} k).δ 0 E = pt (ofLFPCat D))
    (hp : (proj k).app (op ⦋1⦌) E = (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1)) :
    E ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔ ∃ F : C ⟶ D,
      E = edge (Hom.ofFunctor (C := ofLFPCat C) (D := ofLFPCat D) F.functor
        ⟨F.additive, F.linear, F.preservesColimits⟩) := by
  obtain ⟨G, hG, rfl⟩ := exists_edge_ofFunctor_eq E h₁ h₀ hp
  constructor
  · intro hm
    obtain ⟨hadd, hlin, hcolim⟩ := hG
    exact ⟨{ functor := G, additive := hadd, linear := hlin, preservesColimits := hcolim
             isCompact := ((edge_ofFunctor_mem_iff G _).1 hm).2 }, rfl⟩
  · rintro ⟨F, hF⟩
    rw [hF]
    exact (edge_ofFunctor_mem_iff _ _).2
      ⟨⟨C.isLocallyFinitelyPresentable, D.isLocallyFinitelyPresentable⟩, F.isCompact⟩

/-- Two morphisms of the 2-category `CategoryTheory.LFPCat k` give homotopic edges of `LFPOp k`
if and only if their functors are isomorphic: the 2-cells are the natural isomorphisms, all of
them. -/
theorem exists_two_simplex_mem_iff_iso {C D : LFPCat.{w, w, w + 1} k} (F G : C ⟶ D) :
    (∃ τ ∈ (LFPOp.{w} k).obj (op ⦋2⦌),
        (PrOp.{w} k).δ 0 τ = edge (𝟙 (Fam.single (ofLFPCat D))) ∧
        (PrOp.{w} k).δ 1 τ = edge (Hom.ofFunctor (C := ofLFPCat C) (D := ofLFPCat D) F.functor
          ⟨F.additive, F.linear, F.preservesColimits⟩) ∧
        (PrOp.{w} k).δ 2 τ = edge (Hom.ofFunctor (C := ofLFPCat C) (D := ofLFPCat D) G.functor
          ⟨G.additive, G.linear, G.preservesColimits⟩)) ↔
      Nonempty (F.functor ≅ G.functor) := by
  constructor
  · rintro ⟨τ, -, h⟩
    obtain ⟨-, i⟩ := (PrOp.exists_two_simplex_iff _ _).1 ⟨τ, h⟩
    obtain ⟨j⟩ := (Hom.nonempty_functor_iso_iff _ _).1 i
    exact ⟨Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier) j⟩
  · rintro ⟨i⟩
    obtain ⟨τ, h0, h1, h2⟩ := (PrOp.exists_two_simplex_iff
        (Hom.ofFunctor (C := ofLFPCat C) (D := ofLFPCat D) F.functor
          ⟨F.additive, F.linear, F.preservesColimits⟩)
        (Hom.ofFunctor (C := ofLFPCat C) (D := ofLFPCat D) G.functor
          ⟨G.additive, G.linear, G.preservesColimits⟩)).2
      ⟨rfl, (Hom.nonempty_functor_iso_iff _ _).2
        ⟨Functor.isoWhiskerLeft (Pi.eval (fun l => (Fam.single (ofLFPCat C)).cat l) (0 : Fin 1)) i⟩⟩
    refine ⟨τ, (mem_LFPOp_two_iff τ).2 ⟨h2 ▸ ?_, h0 ▸ ?_⟩, h0, h1, h2⟩
    · exact (edge_ofFunctor_mem_iff _ _).2
        ⟨⟨C.isLocallyFinitelyPresentable, D.isLocallyFinitelyPresentable⟩, G.isCompact⟩
    · exact (edge_mem_LFPOp_iff _).2 ⟨fun _ => D.isLocallyFinitelyPresentable,
        fun _ => D.isLocallyFinitelyPresentable, Hom.isCompact_id _⟩

/-- Over a nonzero ring, the tensor product with the free module of countably infinite rank is
cocontinuous and linear but gives no edge of `LFPOp k`: it sends the ring to a module that is
not compact. -/
theorem edge_ofFunctor_tensorLeft_finsupp_not_mem (k : Type w) [CommRing k] [Nontrivial k] :
    edge (Hom.ofFunctor (C := vect k) (D := vect k)
      ((curriedTensor (ModuleCat.{w} k)).obj (ModuleCat.of k (ℕ →₀ k)))
      (additive_linear_preservesColimits_curriedTensor_obj k _)) ∉
        (LFPOp.{w} k).obj (op ⦋1⦌) :=
  fun h => not_isFinitelyPresentable_tensorObj_finsupp_nat k
    (((edge_ofFunctor_mem_iff _ _).1 h).2 (ModuleCat.of k k)
      (PrTensorLemmas.isFinitelyPresentable_regular k))

end LFPOperadSanity

end PrTensor
