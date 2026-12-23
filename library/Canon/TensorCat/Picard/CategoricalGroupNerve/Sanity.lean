/-
Tests of the nerve of a categorical group.
-/
import Canon.TensorCat.Picard.CategoricalGroupNerve
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.CategoricalGroup.CarryCocycle
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Homotopy
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Normalised
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the nerve of a categorical group

For a group seen as a discrete categorical group the nerve is the bar construction: one vertex,
an `n`-simplex for each sequence of `n` elements, faces multiplying neighbours in their order.
It is Mathlib's nerve of the category with one object that the group is.
For a categorical group with a 3-cocycle the triangles carry scalars, free on a triangle and
bound on each tetrahedron by the cocycle.

In any categorical group a triangle with a degenerate edge is the unitor of the other edge, every
simplex is isomorphic to a strictly unital one, and above dimension two an inner horn has at most
one filler.

The nerve is a Kan complex, with the normalised nerve as a deformation retract. Its realisation has
the homotopy groups of the classifying space: the classes of objects, the automorphisms of the unit
object, and no others.
-/

namespace FurtherTheory.FourthInvariant.NerveSanity

open CategoryTheory MonoidalCategory Simplicial

universe u

section Discrete

variable {G : Type u} [Group G]

instance : IsGroupoid (Discrete G) where
  all_isIso f := ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩

instance : IsCategoricalGroup (Discrete G) where
  isUnit_skeleton x := by
    induction x using Quotient.inductionOn with
    | h g =>
      refine isUnit_iff_exists.2 ⟨toSkeleton (Discrete.mk g.as⁻¹), ?_, ?_⟩
      · exact (Skeleton.toSkeleton_tensorObj g (Discrete.mk g.as⁻¹)).symm.trans
          (congrArg toSkeleton (Discrete.ext (mul_inv_cancel g.as)))
      · exact (Skeleton.toSkeleton_tensorObj (Discrete.mk g.as⁻¹) g).symm.trans
          (congrArg toSkeleton (Discrete.ext (inv_mul_cancel g.as)))

variable {ι : Type} [Preorder ι]

/-- Edges multiply along triangles with the first edge on the left, and an edge from a vertex to
itself is `1`. -/
theorem edge_mul (x : Simplex (Discrete G) ι) {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    (x.edge i j p).as * (x.edge j l q).as = (x.edge i l (p.trans q)).as ∧
      (x.edge i i le_rfl).as = 1 :=
  ⟨Discrete.eq_of_hom (x.triangle p q),
    mul_eq_left.1 (Discrete.eq_of_hom (x.triangle (le_refl i) (le_refl i)))⟩

/-- A simplex of a discrete categorical group is fixed by its edges. -/
theorem simplex_ext {x y : Simplex (Discrete G) ι} (h : ∀ i j p, x.edge i j p = y.edge i j p) :
    x = y := by
  obtain ⟨e, t, _, _⟩ := x
  obtain ⟨e', t', _, _⟩ := y
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => h i j p
  congr
  exact Subsingleton.elim _ _

/-- The nerve of a group is its bar construction: an `n`-simplex is freely given by its `n`
consecutive edges.  So there is one vertex and an edge for each element. -/
theorem bar_construction (n : ℕ) : Function.Bijective fun (x : (classifyingSSet (Discrete G)) _⦋n⦌)
    (i : Fin n) => (Simplex.edge x i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as := by
  refine ⟨fun x y h => simplex_ext fun i j p => ?_, fun g => ?_⟩
  · have key : ∀ (x : Simplex (Discrete G) (Fin (n + 1))) (j : Fin (n + 1)),
        (x.edge 0 j (Fin.zero_le j)).as = Fin.partialProd (fun i : Fin n =>
          (x.edge i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as) j := by
      intro x j
      induction j using Fin.induction with
      | zero => rw [Fin.partialProd_zero]; exact (edge_mul x (le_refl 0) (le_refl 0)).2
      | succ j ih =>
        rw [Fin.partialProd_succ, ← ih]
        exact (edge_mul x (Fin.zero_le _) (Fin.castSucc_lt_succ (i := j)).le).1.symm
    refine Discrete.ext ?_
    have hx := (edge_mul x (Fin.zero_le i) p).1
    have hy := (edge_mul y (Fin.zero_le i) p).1
    rw [key x, key x] at hx
    rw [key y, key y] at hy
    simp only [] at h
    rw [h] at hx
    exact mul_left_cancel (hx.trans hy.symm)
  · refine ⟨Simplex.ofVertices ({ toFunctor := 𝟭 (Discrete G) } :
      MonoidalFunctor (Discrete G) (Discrete G)) (Fin.partialProd g), funext fun i => ?_⟩
    show (Fin.partialProd g i.castSucc)⁻¹ * Fin.partialProd g i.succ = g i
    exact Fin.partialProd_right_inv g i

/-- **Mathlib's nerve**: the nerve of a group as a categorical group is that of the category with
one object whose morphisms are the elements, composed from left to right. -/
def nerveIso : classifyingSSet (Discrete G) ≅ nerve (SingleObj Gᵐᵒᵖ) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun x :=
        { obj _ := SingleObj.star _
          map f := MulOpposite.op (Simplex.edge x _ _ (leOfHom f)).as
          map_id i := congrArg MulOpposite.op (edge_mul x (le_refl i) (le_refl i)).2
          map_comp f g := congrArg MulOpposite.op (edge_mul x (leOfHom f) (leOfHom g)).1.symm }
      invFun F :=
        { edge i j p := ⟨MulOpposite.unop (F.map (homOfLE p))⟩
          triangle p q := Discrete.eqToHom
            (congrArg MulOpposite.unop (F.map_comp (homOfLE p) (homOfLE q)).symm)
          triangle_assoc _ _ _ := Subsingleton.elim _ _
          exists_unit i := ⟨Discrete.eqToIso (congrArg MulOpposite.unop (F.map_id i)),
            Subsingleton.elim _ _⟩ }
      left_inv x := simplex_ext fun _ _ _ => rfl
      right_inv F := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by simp; rfl })
    fun f => rfl

/-- There is one vertex. -/
theorem subsingleton_vertices : Subsingleton ((classifyingSSet (Discrete G)) _⦋0⦌) :=
  (bar_construction 0).1.subsingleton

/-- The faces of the triangle with consecutive edges `g, h` are `h`, `g h` and `g`. -/
theorem faces (x : (classifyingSSet (Discrete G)) _⦋2⦌) (g h : G)
    (hg : (Simplex.edge x 0 1 (by decide)).as = g)
    (hh : (Simplex.edge x 1 2 (by decide)).as = h) :
    (Simplex.edge ((classifyingSSet (Discrete G)).δ 0 x) 0 1 (Fin.zero_le _)).as = h ∧
      (Simplex.edge ((classifyingSSet (Discrete G)).δ 1 x) 0 1 (Fin.zero_le _)).as = g * h ∧
      (Simplex.edge ((classifyingSSet (Discrete G)).δ 2 x) 0 1 (Fin.zero_le _)).as = g :=
  ⟨hh, by rw [← hg, ← hh]; exact (edge_mul x _ _).1.symm, hg⟩

/-- A degenerate edge is the unit. -/
theorem degenerate_edge (x : (classifyingSSet (Discrete G)) _⦋0⦌) :
    (Simplex.edge ((classifyingSSet (Discrete G)).σ 0 x) 0 1 (Fin.zero_le _)).as = 1 :=
  (edge_mul (G := G) x (le_refl 0) (le_refl 0)).2

/-- The image of the simplex with vertices `1, g` has the edge `g`. -/
theorem ofVertices_edge (g : G) :
    ((Simplex.ofVertices ({ toFunctor := 𝟭 (Discrete G) } :
      MonoidalFunctor (Discrete G) (Discrete G)) (![1, g] : Fin 2 → G)).edge 0 1
        (Fin.zero_le _)).as = g := by
  show (![(1 : G), g] 0)⁻¹ * ![1, g] 1 = g
  simp

end Discrete

section UnitLaws

universe v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {ι : Type} [Preorder ι]

/-- An invertible action of `E ≅ 𝟙` compatible with its multiplication is the left unitor. -/
theorem eq_leftUnitor {E X : K} (U : E ≅ 𝟙_ K) (a : E ⊗ X ⟶ X)
    (h : ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom ≫ U.inv) ▷ X ≫ a = (α_ E E X).hom ≫ E ◁ a ≫ a) :
    a = U.hom ▷ X ≫ (λ_ X).hom := by
  obtain ⟨f, rfl⟩ : ∃ f : X ⟶ X, a = U.hom ▷ X ≫ (λ_ X).hom ≫ f :=
    ⟨(λ_ X).inv ≫ U.inv ▷ X ≫ a, by simp⟩
  have : IsIso f := IsGroupoid.all_isIso f
  have hr : (α_ E E X).hom ≫ E ◁ (U.hom ▷ X ≫ (λ_ X).hom ≫ f) ≫ U.hom ▷ X ≫ (λ_ X).hom ≫ f =
      ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) ▷ X ≫ (λ_ X).hom ≫ f ≫ f := by
    rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, MonoidalCategory.tensorHom_def]
    simp
  have hl : ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom ≫ U.inv) ▷ X ≫ U.hom ▷ X ≫ (λ_ X).hom ≫ f =
      ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) ▷ X ≫ (λ_ X).hom ≫ f := by
    simp
  rw [hr, hl, cancel_epi, cancel_epi] at h
  rw [show f = 𝟙 X from (cancel_epi f).1 (h.symm.trans (Category.comp_id f).symm)]
  simp

/-- An invertible right action of `E ≅ 𝟙` compatible with its multiplication is the right
unitor. -/
theorem eq_rightUnitor {E X : K} (U : E ≅ 𝟙_ K) (a : X ⊗ E ⟶ X)
    (h : a ▷ E ≫ a = (α_ X E E).hom ≫ X ◁ ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom ≫ U.inv) ≫ a) :
    a = X ◁ U.hom ≫ (ρ_ X).hom := by
  obtain ⟨f, rfl⟩ : ∃ f : X ⟶ X, a = X ◁ U.hom ≫ (ρ_ X).hom ≫ f :=
    ⟨(ρ_ X).inv ≫ X ◁ U.inv ≫ a, by simp⟩
  have : IsIso f := IsGroupoid.all_isIso f
  have hl : (X ◁ U.hom ≫ (ρ_ X).hom ≫ f) ▷ E ≫ X ◁ U.hom ≫ (ρ_ X).hom ≫ f =
      (α_ X E E).hom ≫ X ◁ ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) ≫ (ρ_ X).hom ≫ f ≫ f := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, MonoidalCategory.tensorHom_def',
      unitors_equal]
    simp
  have hr : X ◁ ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom ≫ U.inv) ≫ X ◁ U.hom ≫ (ρ_ X).hom ≫ f =
      X ◁ ((U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) ≫ (ρ_ X).hom ≫ f := by
    simp
  rw [hr, hl, cancel_epi, cancel_epi, cancel_epi] at h
  rw [show f = 𝟙 X from (cancel_epi f).1 (h.trans (Category.comp_id f).symm)]
  simp

/-- The unit laws for a given isomorphism of the edge from a vertex to itself with the unit. -/
private theorem triangle_unit_of (x : Simplex K ι) {i : ι} (U : x.edge i i le_rfl ≅ 𝟙_ K)
    (hU : x.triangle (le_refl i) (le_refl i) ≫ U.hom = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) :
    (∀ (j : ι) (p : i ≤ j),
        x.triangle (le_refl i) p = U.hom ▷ x.edge i j p ≫ (λ_ (x.edge i j p)).hom) ∧
      ∀ (h : ι) (p : h ≤ i),
        x.triangle p (le_refl i) = x.edge h i p ◁ U.hom ≫ (ρ_ (x.edge h i p)).hom := by
  have hU' : x.triangle (le_refl i) (le_refl i) = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom ≫ U.inv := by
    rw [← Category.assoc, ← hU, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨fun j p => eq_leftUnitor U _ ?_, fun h p => eq_rightUnitor U _ ?_⟩
  · exact (congrArg (fun t => t ▷ _ ≫ _) hU'.symm).trans
      (x.triangle_assoc (le_refl i) (le_refl i) p)
  · exact (x.triangle_assoc p (le_refl i) (le_refl i)).trans
      (congrArg (fun t => _ ≫ _ ◁ t ≫ _) hU')

/-- The unit laws: a triangle with a degenerate edge is the unitor of the other edge. -/
theorem triangle_unit (x : Simplex K ι) (i : ι) :
    ∃ U : x.edge i i le_rfl ≅ 𝟙_ K,
      (∀ (j : ι) (p : i ≤ j),
        x.triangle (le_refl i) p = U.hom ▷ x.edge i j p ≫ (λ_ (x.edge i j p)).hom) ∧
      ∀ (h : ι) (p : h ≤ i),
        x.triangle p (le_refl i) = x.edge h i p ◁ U.hom ≫ (ρ_ (x.edge h i p)).hom := by
  obtain ⟨U, hU⟩ := x.exists_unit i
  exact ⟨U, triangle_unit_of x U hU⟩

/-- A simplex carried along isomorphisms of its edges. -/
private def transport (x : Simplex K ι) (E : ∀ i j : ι, i ≤ j → K)
    (φ : ∀ i j p, x.edge i j p ≅ E i j p) : Simplex K ι where
  edge := E
  triangle {i j l} p q := ((φ i j p).inv ⊗ₘ (φ j l q).inv) ≫ x.triangle p q ≫ (φ i l _).hom
  triangle_assoc {i j l m} p q r := by
    have h := x.triangle_assoc p q r
    have hl {X Y Z W V : K} (f : X ⟶ Y) (c : Y ≅ Z) (g : V ⟶ W) :
        (f ≫ c.hom) ▷ V ≫ (c.inv ⊗ₘ g) = f ⊗ₘ g := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, c.hom_inv_id,
        Category.comp_id, Category.id_comp]
    have hr {X Y Z W V : K} (f : X ⟶ Y) (c : Y ≅ Z) (g : V ⟶ W) :
        V ◁ (f ≫ c.hom) ≫ (g ⊗ₘ c.inv) = g ⊗ₘ f := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, c.hom_inv_id,
        Category.comp_id, Category.id_comp]
    rw [← Category.assoc (((φ i j p).inv ⊗ₘ (φ j l q).inv)), reassoc_of% hl,
      ← Category.assoc (((φ j l q).inv ⊗ₘ (φ l m r).inv)), reassoc_of% hr]
    have h₁ : ((((φ i j p).inv ⊗ₘ (φ j l q).inv) ≫ x.triangle p q) ⊗ₘ (φ l m r).inv) =
        (((φ i j p).inv ⊗ₘ (φ j l q).inv) ⊗ₘ (φ l m r).inv) ≫ x.triangle p q ▷ x.edge l m r := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h₂ : ((φ i j p).inv ⊗ₘ (((φ j l q).inv ⊗ₘ (φ l m r).inv) ≫ x.triangle q r)) =
        ((φ i j p).inv ⊗ₘ ((φ j l q).inv ⊗ₘ (φ l m r).inv)) ≫ x.edge i j p ◁ x.triangle q r := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h₁, h₂, Category.assoc, reassoc_of% h, Category.assoc, associator_naturality_assoc]
  exists_unit i := by
    obtain ⟨U, hU⟩ := x.exists_unit i
    refine ⟨(φ i i le_rfl).symm ≪≫ U, ?_⟩
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hU,
      ← tensorHom_comp_tensorHom, Category.assoc]

open Classical in
/-- **Strictly unital simplices suffice**: every simplex is isomorphic to one in which the edge from
a vertex to itself is the unit and the triangles on it are the unitors. -/
theorem exists_strictlyUnital (x : Simplex K ι) : ∃ y : Simplex K ι,
    (∃ φ : ∀ i j p, x.edge i j p ≅ y.edge i j p, ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      x.triangle p q ≫ (φ i l (p.trans q)).hom =
        ((φ i j p).hom ⊗ₘ (φ j l q).hom) ≫ y.triangle p q) ∧
    ∀ i, ∃ e : y.edge i i le_rfl = 𝟙_ K,
      (∀ (j : ι) (p : i ≤ j), y.triangle (le_refl i) p =
        eqToHom e ▷ y.edge i j p ≫ (λ_ (y.edge i j p)).hom) ∧
      ∀ (h : ι) (p : h ≤ i), y.triangle p (le_refl i) =
        y.edge h i p ◁ eqToHom e ≫ (ρ_ (y.edge h i p)).hom := by
  choose U hU using x.exists_unit
  let E (i j : ι) (p : i ≤ j) : K := if i = j then 𝟙_ K else x.edge i j p
  have hE (i : ι) : E i i le_rfl = 𝟙_ K := if_pos rfl
  let φ (i j : ι) (p : i ≤ j) : x.edge i j p ≅ E i j p :=
    if h : i = j then eqToIso (by subst h; rfl) ≪≫ U i ≪≫ eqToIso (if_pos h).symm
    else eqToIso (if_neg h).symm
  have hφ (i : ι) : φ i i le_rfl = U i ≪≫ eqToIso (hE i).symm := by
    simp only [φ, dif_pos, eqToIso_refl, Iso.refl_trans]
  refine ⟨transport x E φ, ⟨φ, fun {i j l} p q => ?_⟩, fun i => ⟨hE i, ?_⟩⟩
  · have h : x.triangle p q ≫ (φ i l (p.trans q)).hom = ((φ i j p).hom ⊗ₘ (φ j l q).hom) ≫
        ((φ i j p).inv ⊗ₘ (φ j l q).inv) ≫ x.triangle p q ≫ (φ i l (p.trans q)).hom := by
      rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp]
    exact h
  · refine triangle_unit_of (transport x E φ) (eqToIso (hE i)) ?_
    have h : (((φ i i le_rfl).inv ⊗ₘ (φ i i le_rfl).inv) ≫ x.triangle (le_refl i) (le_refl i) ≫
        (φ i i le_rfl).hom) ≫ (eqToIso (hE i)).hom =
        ((eqToIso (hE i)).hom ⊗ₘ (eqToIso (hE i)).hom) ≫ (λ_ (𝟙_ K)).hom := by
      rw [hφ, Iso.trans_hom, Iso.trans_inv, Category.assoc, Category.assoc, Category.assoc,
        reassoc_of% (hU i), ← tensorHom_comp_tensorHom]
      simp
    exact h

end UnitLaws

section Fillers

universe v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- The face opposite to a vertex has the edges that miss it. -/
private theorem edge_eq_of_face {n : ℕ} {x y : (classifyingSSet K) _⦋n + 1⦌} {m : Fin (n + 2)}
    (h : (classifyingSSet K).δ m x = (classifyingSSet K).δ m y) {i j : Fin (n + 2)} (p : i ≤ j)
    (hi : i ≠ m) (hj : j ≠ m) : Simplex.edge x i j p = Simplex.edge y i j p := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  have p' : i ≤ j := by simpa using p
  exact congrArg (fun z : (classifyingSSet K) _⦋n⦌ => Simplex.edge z i j p') h

/-- The face opposite to a vertex has the triangles that miss it. -/
private theorem triangle_heq_of_face {n : ℕ} {x y : (classifyingSSet K) _⦋n + 1⦌} {m : Fin (n + 2)}
    (h : (classifyingSSet K).δ m x = (classifyingSSet K).δ m y) {i j l : Fin (n + 2)} (p : i ≤ j)
    (q : j ≤ l) (hi : i ≠ m) (hj : j ≠ m) (hl : l ≠ m) :
    HEq (Simplex.triangle x p q) (Simplex.triangle y p q) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hl
  have p' : i ≤ j := by simpa using p
  have q' : j ≤ l := by simpa using q
  exact congr_arg_heq (fun z : (classifyingSSet K) _⦋n⦌ => Simplex.triangle z p' q') h

/-- **Inner horns have at most one filler above dimension two**: two `n`-simplices, `n ≥ 3`, that
agree on all faces but an inner one are equal. -/
theorem eq_of_faces {n : ℕ} {x y : (classifyingSSet K) _⦋n + 3⦌} {m : Fin (n + 4)} (h₀ : m ≠ 0)
    (h₁ : m ≠ Fin.last (n + 3))
    (h : ∀ i, i ≠ m → (classifyingSSet K).δ i x = (classifyingSSet K).δ i y) : x = y := by
  have key (s : Finset (Fin (n + 4))) (hs : s.card < n + 4) : ∃ t, t ∉ s := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun t _ => hc t : Finset.univ ⊆ s)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have he (i j : Fin (n + 4)) (p : i ≤ j) : Simplex.edge x i j p = Simplex.edge y i j p := by
    obtain ⟨t, ht⟩ := key {i, j, m} (Finset.card_le_three.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact edge_eq_of_face (h t ht.2.2) p (Ne.symm ht.1) (Ne.symm ht.2.1)
  have ht {i j l : Fin (n + 4)} (p : i ≤ j) (q : j ≤ l) (s : Fin (n + 4)) (hs : s ≠ m)
      (hi : i ≠ s) (hj : j ≠ s) (hl : l ≠ s) :
      HEq (Simplex.triangle x p q) (Simplex.triangle y p q) :=
    triangle_heq_of_face (h s hs) p q hi hj hl
  clear h
  obtain ⟨e, t, ha, _⟩ := x
  obtain ⟨e', t', ha', _⟩ := y
  obtain rfl : e = e' := funext fun i => funext fun j => funext fun p => he i j p
  have ht' {i j l : Fin (n + 4)} (p : i ≤ j) (q : j ≤ l) (s : Fin (n + 4)) (hs : s ≠ m)
      (hi : i ≠ s) (hj : j ≠ s) (hl : l ≠ s) : t p q = t' p q := eq_of_heq (ht p q s hs hi hj hl)
  congr
  refine funext fun i => funext fun j => funext fun l => funext fun p => funext fun q => ?_
  by_cases hs : ∃ s, s ≠ m ∧ i ≠ s ∧ j ≠ s ∧ l ≠ s
  · obtain ⟨s, hs, hi, hj, hl⟩ := hs
    exact ht' p q s hs hi hj hl
  obtain rfl : n = 0 := by
    by_contra hn
    obtain ⟨s, hs'⟩ := key {m, i, j, l} (Finset.card_le_four.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    exact hs ⟨s, hs'.1, Ne.symm hs'.2.1, Ne.symm hs'.2.2.1, Ne.symm hs'.2.2.2⟩
  have a := ha (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)
  have a' := ha' (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)
  rw [← ht' (i := 0) (j := 1) (l := 2) _ _ 3 (Ne.symm h₁) (by decide) (by decide) (by decide),
    ← ht' (i := 1) (j := 2) (l := 3) _ _ 0 (Ne.symm h₀) (by decide) (by decide) (by decide)] at a'
  have hm : ∀ m : Fin 4, m ≠ 0 → m ≠ 3 → m = 1 ∨ m = 2 := by decide
  rcases hm m h₀ h₁ with rfl | rfl
  · have hi : ∀ i j l : Fin 4, i ≤ j → j ≤ l → (¬ ∃ s, s ≠ 1 ∧ i ≠ s ∧ j ≠ s ∧ l ≠ s) →
        i = 0 ∧ j = 2 ∧ l = 3 := by decide
    obtain ⟨rfl, rfl, rfl⟩ := hi i j l p q hs
    rw [← ht' (i := 0) (j := 1) (l := 3) _ _ 2 (by decide) (by decide) (by decide) (by decide)]
      at a'
    have := IsGroupoid.all_isIso (t (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    exact (cancel_epi _).1 (a.trans a'.symm)
  · have hi : ∀ i j l : Fin 4, i ≤ j → j ≤ l → (¬ ∃ s, s ≠ 2 ∧ i ≠ s ∧ j ≠ s ∧ l ≠ s) →
        i = 0 ∧ j = 1 ∧ l = 3 := by decide
    obtain ⟨rfl, rfl, rfl⟩ := hi i j l p q hs
    rw [← ht' (i := 0) (j := 2) (l := 3) _ _ 1 (by decide) (by decide) (by decide) (by decide)]
      at a'
    have := IsGroupoid.all_isIso (t (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    have a₀ := a.symm.trans a'
    exact (cancel_epi _).1 ((cancel_epi _).1 a₀)

end Fillers

section HomotopyType

universe v

open FurtherNotions.CategoricalGroupNerve
open scoped Topology

variable (K : Type u) [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- **The nerve is a Kan complex.** -/
theorem kanComplex : SSet.KanComplex (classifyingSSet K) :=
  kanComplex_classifyingSSet

/-- **The classifying space** is connected; its fundamental group is the group of isomorphism
classes of objects, its second homotopy group that of automorphisms of the unit object, and the
others are trivial. -/
theorem homotopyGroups (v : (classifyingSSet K) _⦋0⦌) :
    PathConnectedSpace (SSet.toTop.obj (classifyingSSet K)) ∧
    Nonempty (π_ 1 (SSet.toTop.obj (classifyingSSet K)) (SSet.realizationPoint v) ≃* Skeleton K) ∧
    Nonempty (π_ 2 (SSet.toTop.obj (classifyingSSet K)) (SSet.realizationPoint v) ≃* Aut (𝟙_ K)) ∧
    ∀ n, 3 ≤ n → Subsingleton
      (π_ n (SSet.toTop.obj (classifyingSSet K)) (SSet.realizationPoint v)) :=
  ⟨pathConnectedSpace K, nonempty_pi_one_mulEquiv v, nonempty_pi_two_mulEquiv v,
    fun _ => subsingleton_pi v⟩

/-- For a group `G` it is a space with fundamental group `G` and no other homotopy group. -/
theorem homotopyGroups_discrete (G : Type u) [Group G] (v : (classifyingSSet (Discrete G)) _⦋0⦌) :
    Nonempty (π_ 1 (SSet.toTop.obj (classifyingSSet (Discrete G))) (SSet.realizationPoint v) ≃* G) ∧
    ∀ n, 2 ≤ n → Subsingleton
      (π_ n (SSet.toTop.obj (classifyingSSet (Discrete G))) (SSet.realizationPoint v)) := by
  obtain ⟨-, ⟨e₁⟩, ⟨e₂⟩, h⟩ := homotopyGroups (Discrete G) v
  let f : G →ₙ* Skeleton (Discrete G) :=
    ⟨fun g => toSkeleton ⟨g⟩, fun g h => Skeleton.toSkeleton_tensorObj (Discrete.mk g) ⟨h⟩⟩
  have hf : Function.Bijective f := ⟨fun g h e => by
    obtain ⟨i⟩ : Nonempty (Discrete.mk g ≅ ⟨h⟩) := Quotient.exact e
    exact Discrete.eq_of_hom i.hom, fun x => by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact ⟨g.as, rfl⟩⟩
  refine ⟨⟨e₁.trans (MulEquiv.ofBijective f hf).symm⟩, fun n hn => ?_⟩
  obtain rfl | hn := hn.eq_or_lt
  · have : Subsingleton (Aut (𝟙_ (Discrete G))) := ⟨fun a b => Iso.ext (Subsingleton.elim _ _)⟩
    exact e₂.toEquiv.subsingleton
  · exact h n hn

variable {K} in
/-- In a simplex of **the normalised nerve** the edge from a vertex to itself is the unit object and
the triangles on it are the unitors. -/
theorem mem_normalisedNerve_iff {n : ℕ} (x : (classifyingSSet K) _⦋n⦌) :
    x ∈ (normalisedNerve K).obj _ ↔ ∀ i, ∃ e : Simplex.edge x i i le_rfl = 𝟙_ K,
      (∀ j (p : i ≤ j), Simplex.triangle x (le_refl i) p =
        eqToHom e ▷ Simplex.edge x i j p ≫ (λ_ (Simplex.edge x i j p)).hom) ∧
      ∀ h (p : h ≤ i), Simplex.triangle x p (le_refl i) =
        Simplex.edge x h i p ◁ eqToHom e ≫ (ρ_ (Simplex.edge x h i p)).hom :=
  ⟨fun H i => let ⟨e, he⟩ := H i
    ⟨e, fun _ p => triangle_eq_unitEdgeLeft he p, fun _ p => triangle_eq_unitEdgeRight he p⟩,
    fun H i => let ⟨e, he, _⟩ := H i; ⟨e, he i le_rfl⟩⟩

/-- The normalised nerve has one vertex. -/
theorem existsUnique_vertex : ∃! v : (classifyingSSet K) _⦋0⦌, v ∈ (normalisedNerve K).obj _ := by
  let v : Simplex K (Fin 1) :=
    { edge := fun _ _ _ => 𝟙_ K
      triangle := fun _ _ => (λ_ (𝟙_ K)).hom
      triangle_assoc := fun _ _ _ => by monoidal
      exists_unit := fun _ => ⟨Iso.refl _, by simp⟩ }
  refine ⟨v, fun _ => ⟨rfl, by simp [unitEdgeLeft, v]⟩, fun w hw => ?_⟩
  obtain ⟨e, he⟩ := hw 0
  have key {E : K} (h : E = 𝟙_ K) : HEq (unitEdgeLeft (eqToIso h) E) (λ_ (𝟙_ K)).hom := by
    subst h
    simp [unitEdgeLeft]
  exact vertex_ext e ((heq_of_eq he).trans (key e))

/-- **The normalised nerve is a deformation retract of the nerve**, so both have the same homotopy
type. -/
theorem deformationRetraction : ∃ r : classifyingSSet K ⟶ normalisedNerve K,
    (normalisedNerve K).ι ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (𝟙 (classifyingSSet K)) (r ≫ (normalisedNerve K).ι)) :=
  exists_deformationRetraction K

end HomotopyType

section Cocycle

/-- The group of order two. -/
abbrev Z₂ : Type := Multiplicative (ZMod 2)

/-- The 3-cocycle of `Z₂` that is nontrivial: the product of the three arguments in `ZMod 2`. -/
def omega (v : Z₂ × Z₂ × Z₂) : Z₂ :=
  Multiplicative.ofAdd (v.1.toAdd * v.2.1.toAdd * v.2.2.toAdd)

instance : Fact (@groupCohomology.IsMulActionCocycle₃ Z₂ Z₂ _ _
    (MulAction.compHom Z₂ (1 : Z₂ →* MulAut Z₂)).toSMul omega) :=
  (groupCohomology.isMulCocycle₃OnProd_iff.2 (by decide) :
    groupCohomology.IsMulCocycle₃OnProd omega).fact_isMulActionCocycle₃

/-- The categorical group of `Z₂` with the cocycle `omega`. -/
abbrev K : Type := GrCategory (1 : Z₂ →* MulAut Z₂) omega

open TensorCat.DeltaCategory in
/-- With the cocycle no tetrahedron whose consecutive edges are all `g ≠ 1` has all its triangles
trivial. -/
theorem not_flat_tetrahedron (x : Simplex K (Fin 4))
    (h₁ : (x.edge 0 1 (by decide)).as = Multiplicative.ofAdd 1)
    (h₂ : (x.edge 1 2 (by decide)).as = Multiplicative.ofAdd 1)
    (h₃ : (x.edge 2 3 (by decide)).as = Multiplicative.ofAdd 1) :
    ¬ ∀ (i j l : Fin 4) (p : i ≤ j) (q : j ≤ l), scalar (x.triangle p q) = 1 := by
  intro h
  have e := congrArg scalar (x.triangle_assoc (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
    (by decide) (by decide))
  change scalar (x.triangle _ _) * scalar (x.triangle _ _) =
    omega ((x.edge 0 1 _).as, (x.edge 1 2 _).as, (x.edge 2 3 _).as) *
      (scalar (x.triangle _ _) * scalar (x.triangle _ _)) at e
  rw [h, h, h, h, h₁, h₂, h₃] at e
  exact absurd e (by decide)

open TensorCat.DeltaCategory in
/-- The scalar of a triangle is free: two triangles have the same edges and different scalars. -/
theorem exists_two_fillers : ∃ x y : Simplex K (Fin 3), (∀ i j p, x.edge i j p = y.edge i j p) ∧
    scalar (x.triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)) ≠
      scalar (y.triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)) := by
  let s (a : Z₂) : Simplex K (Fin 3) :=
    { edge := fun _ _ _ => of 1
      triangle := fun {i j l} _ _ => homMk (one_mul 1) (if i < j ∧ j < l then a else 1)
      triangle_assoc := fun {i j l m} p q r => hom_ext <| by
        change (if i < j ∧ j < l then a else 1) * (if i < l ∧ l < m then a else 1) =
          omega (1, 1, 1) *
            ((if j < l ∧ l < m then a else 1) * (if i < j ∧ j < m then a else 1))
        revert a
        revert p q r
        revert i j l m
        decide
      exists_unit := fun i => ⟨Iso.refl _, hom_ext <| by
        change (if i < i ∧ i < i then a else 1) * 1 = 1 * 1 * (omega (1, 1, 1))⁻¹
        simp [omega]⟩ }
  refine ⟨s 1, s (Multiplicative.ofAdd 1), fun _ _ _ => rfl, ?_⟩
  show (if (0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2 then (1 : Z₂) else 1) ≠
    if (0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2 then Multiplicative.ofAdd 1 else 1
  decide

open TensorCat.DeltaCategory in
open scoped Topology in
/-- Its classifying space has two homotopy groups, both of order two. -/
theorem homotopyGroups_omega (v : (classifyingSSet K) _⦋0⦌) :
    Nonempty (π_ 1 (SSet.toTop.obj (classifyingSSet K)) (SSet.realizationPoint v) ≃* Z₂) ∧
    Nonempty (π_ 2 (SSet.toTop.obj (classifyingSSet K)) (SSet.realizationPoint v) ≃* Z₂) := by
  obtain ⟨-, ⟨e₁⟩, ⟨e₂⟩, -⟩ := homotopyGroups K v
  have h₁ : Function.Bijective
      (CategoryTheory.GrCategoryModel.degreeClass (1 : Z₂ →* MulAut Z₂) omega) :=
    ⟨fun g h e => by
      obtain ⟨i⟩ : Nonempty ((of g : K) ≅ of h) := Quotient.exact e
      exact as_eq_of_hom i.hom, fun x => by
      obtain ⟨X, rfl⟩ := Quotient.exists_rep x
      exact ⟨as X, rfl⟩⟩
  let s : Aut (𝟙_ K) ≃* Z₂ :=
    { toFun := fun a => scalar a.hom
      invFun := CategoryTheory.GrCategoryModel.autScalar (1 : Z₂ →* MulAut Z₂) omega
      left_inv := fun a => Iso.ext (hom_ext rfl)
      right_inv := fun _ => rfl
      map_mul' := fun a b => mul_comm (scalar b.hom) (scalar a.hom) }
  exact ⟨⟨e₁.trans (MulEquiv.ofBijective _ h₁).symm⟩, ⟨e₂.trans s⟩⟩

end Cocycle

end FurtherTheory.FourthInvariant.NerveSanity
