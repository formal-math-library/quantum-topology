/-
Tests for disjoint union of open surfaces on chains.
-/
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.StatementNotions.OpenModuli.FreeSurface
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.BranesUnion
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Morphisms
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Permutations
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# Tests for disjoint union of open surfaces

* The product of boundary types lists the boundaries of the first factor first.
* On boundary types, unit, exchange and rebracketing it is disjoint union of cellular chains.
* The product of two surfaces is their disjoint union; its section is the product of the sections.
* The braiding consists of strips that cross, and is not the identity.
* The symmetric groups act on products through the braiding.
* The functor that a map of D-branes gives is symmetric monoidal.
* With odd powers of the determinant lines, the union of two equal discs is zero.
-/

noncomputable section

namespace StatementNotions.OpenModuli.ModuliUnionSanity

universe u

open AlgebraicTopology CategoryTheory ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory
open Module ModuliChains
open scoped TensorProduct

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {n : ℕ} {X X' Y Y' : ModuliChains K d L}

/-- The boundaries of the first factor come first. -/
theorem tensorObj_boundary :
    List.ofFn (tensorObj (R := K) X Y).boundary.1.src =
        List.ofFn X.boundary.1.src ++ List.ofFn Y.boundary.1.src ∧
      List.ofFn (tensorObj (R := K) X Y).boundary.1.tgt =
        List.ofFn X.boundary.1.tgt ++ List.ofFn Y.boundary.1.tgt :=
  ⟨List.ofFn_fin_append _ _, List.ofFn_fin_append _ _⟩

/-- The product does not commute. -/
theorem exists_tensorObj_ne {a b : L} (h : a ≠ b) :
    ∃ X Y : ModuliChains K d L, tensorObj (R := K) X Y ≠ tensorObj (R := K) Y X :=
  ⟨⟨⟨⟨0, 1, fun _ => a, fun _ => a⟩, rfl⟩⟩, ⟨⟨⟨0, 1, fun _ => b, fun _ => b⟩, rfl⟩⟩, fun e => h <|
    Option.some.inj (congrArg (fun Z : ModuliChains K d L => (List.ofFn Z.boundary.1.src)[0]?) e)⟩

/-- The object with the same boundaries in the category `OC^d_Λ`, whose morphisms are the cellular
chains of open–closed surfaces. -/
def cellular (X : ModuliChains K d L) : OpenClosed K d L :=
  ⟨X.boundary.1⟩

/-- The disjoint union here and that of cellular chains, `OpenClosed.disjointUnion`, are one
operation on boundary types, with one unit.  In both, exchange and rebracketing are the strips of
one identification of the boundaries. -/
theorem cellular_disjointUnion (X Y Z : ModuliChains K d L) :
    (cellular (StrictUnitalDGSymmetricMonoidalCategory.unit (R := K)) : OpenClosed K d L) =
        StrictUnitalDGSymmetricMonoidalCategory.unit (R := K) ∧
      cellular (tensorObj (R := K) X Y) = tensorObj (R := K) (cellular X) (cellular Y) ∧
      (∃ e, (braiding (R := K) X Y).hom = SurfaceChains.strips K d e ∧
        (braiding (R := K) (cellular X) (cellular Y)).hom = surfaceRelabel K d e) ∧
      ∃ e, (associator (R := K) X Y Z).hom = SurfaceChains.strips K d e ∧
        (associator (R := K) (cellular X) (cellular Y) (cellular Z)).hom = surfaceRelabel K d e :=
  ⟨rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- The union of two surfaces. -/
theorem tensorHom_surface {x : TwistedSimplex (det K d X.boundary X'.boundary) 0 e}
    {y : TwistedSimplex (det K d Y.boundary Y'.boundary) 0 e'}
    {z : TwistedSimplex (det K d (X.boundary.union Y.boundary) (X'.boundary.union Y'.boundary)) 0
      (e + e')} (h : x.IsUnion y z) : tensorHom (R := K) (surface x) (surface y) =
      surface (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) X' Y') z :=
  SurfaceChains.union_surfaceChain h

/-- The section over the union is the product of the sections under the isomorphism of the
determinant line of a union with the tensor product of the lines of its parts. -/
theorem tensorHom_surface_of_lineEquiv
    {x : TwistedSimplex (det K d X.boundary X'.boundary) 0 e}
    {y : TwistedSimplex (det K d Y.boundary Y'.boundary) 0 e'}
    {z : TwistedSimplex (det K d (X.boundary.union Y.boundary) (X'.boundary.union Y'.boundary)) 0
      (e + e')} {i j} (h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j)
    (hz : h.lineEquiv K d ((x.2 : x.1.detSections K d e).1 ⊗ₜ (y.2 : y.1.detSections K d e').1) =
      (z.2 : z.1.detSections K d (e + e')).1) : tensorHom (R := K) (surface x) (surface y) =
        surface (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) X' Y') z :=
  tensorHom_surface ⟨i, j, h, .union h hz⟩

/-- In coordinates: at bases of the cohomology groups that are adapted to the exact sequence of a
union, the coordinate of its section is the product of those of the parts, up to a sign. -/
theorem tensorHom_surface_of_apply {x : TwistedSimplex (det K d X.boundary X'.boundary) 0 e}
    {y : TwistedSimplex (det K d Y.boundary Y'.boundary) 0 e'}
    {z : TwistedSimplex (det K d (X.boundary.union Y.boundary) (X'.boundary.union Y'.boundary)) 0
      (e + e')} {i j} (h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j) {p q r s t : ℕ}
    {y₀ : Basis (Fin p) ℤ (relativeCohomology ℤ _ ℤ y.1.outgoingPart 0)}
    {y₁ : Basis (Fin (r + s)) ℤ (relativeCohomology ℤ _ ℤ y.1.outgoingPart 1)}
    {x₀ : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ _ ℤ x.1.outgoingPart 0)}
    {x₁ : Basis (Fin t) ℤ (relativeCohomology ℤ _ ℤ x.1.outgoingPart 1)}
    {z₀ : Basis (Fin (p + q)) ℤ (relativeCohomology ℤ _ ℤ z.1.outgoingPart 0)}
    {z₁ : Basis (Fin (s + t)) ℤ (relativeCohomology ℤ _ ℤ z.1.outgoingPart 1)}
    (hb : IsAdapted (totalMap h.right.1.1) (totalMap h.left.1.1) p q r s t y₀ y₁ x₀ x₁ z₀ z₁)
    (hz : z.line.1 _ _ z₀ z₁ =
      (d * (s * (q + t))).negOnePow • (x.line.1 _ _ x₀ x₁ * y.line.1 _ _ y₀ y₁)) :
    tensorHom (R := K) (surface x) (surface y) =
      surface (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) X' Y') z := by
  refine tensorHom_surface_of_lineEquiv h
    (z.1.relativeEquiv.injective (linePower.ext_apply z₀ z₁ ?_))
  exact ((h.existsUnique_isGluing K d).choose_spec.1 p q r s t y₀ y₁ x₀ x₁ z₀ z₁ hb _ _ _ _ _
    (OpenClosedFamily.isRelative_iff.2 rfl) (OpenClosedFamily.isRelative_iff.2 rfl)
    (OpenClosedFamily.isRelative_iff.2 rfl)).trans hz.symm

/-- The braiding consists of strips that exchange the boundaries. -/
theorem surface_eq_braiding
    {x : TwistedSimplex (det K d (X.boundary.union Y.boundary) (Y.boundary.union X.boundary)) 0 0}
    (h : x.IsStrip (.swap X.boundary.1 Y.boundary.1)) :
    surface (X := tensorObj (R := K) X Y) (Y := tensorObj (R := K) Y X) x =
      (braiding (R := K) X Y).hom :=
  SurfaceChains.surfaceChain_eq_strips h

/-- The braiding of an object with itself is not the identity. -/
theorem braiding_hom_ne_id (h : X.boundary.1.numOpen ≠ 0) :
    (braiding (R := K) X X).hom ≠ 𝟙 (tensorObj (R := K) X X) :=
  SurfaceChains.strips_ne_strips (α := X.boundary.union X.boundary)
    (β := X.boundary.union X.boundary) (e := .swap X.boundary.1 X.boundary.1) (e' := .refl _)
    (k := ⟨0, Nat.add_pos_left (Nat.pos_of_ne_zero h) _⟩) fun he =>
      h ((if_pos (Nat.pos_of_ne_zero h)).symm.trans
        ((BoundaryIso.swap_intervals_val _).symm.trans (congrArg Fin.val he)))

section Permutations

variable {a b c : Fin n → ModuliChains K d L} {σ τ : Equiv.Perm (Fin n)}

/-- These isomorphisms compose as in the symmetric group. -/
theorem permutation_trans (h : ∀ i, b i = a (σ i)) (h' : ∀ i, c i = b (τ i))
    (h'' : ∀ i, c i = a ((σ * τ) i)) :
    permutation τ h' ≪≫ permutation σ h = permutation (σ * τ) h'' := by
  refine Iso.ext ((SurfaceChains.strips_comp_strips _ _).trans (congrArg _ ?_))
  refine (existsUnique_permutation h'').unique (fun i k l hl => ?_)
    (existsUnique_permutation h'').choose_spec.1
  have hk : k.val < (b (τ i)).boundary.1.numOpen := by
    rw [← h' i]
    exact k.2
  exact (congrArg _ ((existsUnique_permutation h').choose_spec.1 i k ⟨k, hk⟩ rfl)).trans
    ((existsUnique_permutation h).choose_spec.1 (τ i) ⟨k, hk⟩ l hl)

/-- A permutation that keeps the first factor. -/
theorem permutation_cons (X : ModuliChains K d L) (h : ∀ i, b i = a (σ i))
    (h' : ∀ i, (Fin.cons X b : Fin (n + 1) → ModuliChains K d L) i =
      (Fin.cons X a : Fin (n + 1) → ModuliChains K d L) (Equiv.Perm.decomposeFin.symm (0, σ) i)) :
    (permutation (Equiv.Perm.decomposeFin.symm (0, σ)) h').hom =
      tensorHom (R := K) (𝟙 X) (permutation σ h).hom := by
  have hk : ∀ i j, Equiv.Perm.decomposeFin.symm (0, σ) i = j → ∀ k l, k.val = l.val →
      ((BoundaryIso.refl X.boundary.1).union (existsUnique_permutation h).choose).intervals
        (place (Fin.cons X b) i k) = place (Fin.cons X a) j l := by
    intro i j hj k l hl
    induction i using Fin.cases with
    | zero =>
      obtain rfl : 0 = j := (Equiv.Perm.decomposeFin_symm_apply_zero 0 σ).symm.trans hj
      obtain rfl : k = l := Fin.ext hl
      exact BoundaryIso.union_intervals_castAdd _ _ k
    | succ i =>
      obtain rfl : (σ i).succ = j := by
        rw [← hj]
        simp
      exact (BoundaryIso.union_intervals_natAdd _ _ _).trans
        (congrArg (Fin.natAdd _) ((existsUnique_permutation h).choose_spec.1 i k l hl))
  have key : (BoundaryIso.refl X.boundary.1).union (existsUnique_permutation h).choose =
      (existsUnique_permutation h').choose :=
    (existsUnique_permutation h').unique (fun i => hk i _ rfl)
      (existsUnique_permutation h').choose_spec.1
  refine Eq.trans ?_
    (tensorHom_strips (.refl X.boundary.1) (existsUnique_permutation h).choose).symm
  rw [key]
  rfl

/-- The exchange of the first two factors is the braiding. -/
theorem permutation_swap (X Y : ModuliChains K d L)
    (h : ∀ i, (Fin.cons X (Fin.cons Y a) : Fin (n + 2) → ModuliChains K d L) i =
      (Fin.cons Y (Fin.cons X a) : Fin (n + 2) → ModuliChains K d L) (Equiv.swap 0 1 i)) :
    (associator (R := K) X Y (prod a)).hom ≫ (permutation (Equiv.swap 0 1) h).hom =
      tensorHom (R := K) (braiding (R := K) X Y).hom (𝟙 (prod a)) ≫
        (associator (R := K) Y X (prod a)).hom := by
  have hk : ∀ i j, Equiv.swap 0 1 i = j → ∀ k l, k.val = l.val →
      (existsUnique_permutation h).choose.intervals (place (Fin.cons X (Fin.cons Y a)) i k) =
        place (Fin.cons Y (Fin.cons X a)) j l := by
    rintro i _ rfl
    exact (existsUnique_permutation h).choose_spec.1 i
  have key : (BoundaryIso.assoc X.boundary.1 Y.boundary.1 (prod a).boundary.1).trans
      (existsUnique_permutation h).choose =
        ((BoundaryIso.swap X.boundary.1 Y.boundary.1).union (.refl (prod a).boundary.1)).trans
          (.assoc Y.boundary.1 X.boundary.1 (prod a).boundary.1) := by
    refine BoundaryIso.ext_apply (fun c => ?_) fun o => ?_
    · exact absurd (c.2.trans_eq (tensorObj (R := K) (tensorObj (R := K) X Y) (prod a)).boundary.2)
        (Nat.not_lt_zero _)
    · induction o using Fin.addCases with
      | left o =>
        refine Eq.trans ?_ (congrArg Fin.val (BoundaryIso.union_intervals_castAdd
          (.swap X.boundary.1 Y.boundary.1) (.refl (prod a).boundary.1) o)).symm
        induction o using Fin.addCases with
        | left k =>
          refine (congrArg Fin.val (hk 0 1 (Equiv.swap_apply_left 0 1) k k rfl)).trans ?_
          exact (congrArg Fin.val (finAddFlip_apply_castAdd k Y.boundary.1.numOpen)).symm
        | right k =>
          refine (congrArg Fin.val (hk 1 0 (Equiv.swap_apply_right 0 1) k k rfl)).trans ?_
          exact (congrArg Fin.val (finAddFlip_apply_natAdd k X.boundary.1.numOpen)).symm
      | right o =>
        refine Eq.trans ?_ (congrArg Fin.val (BoundaryIso.union_intervals_natAdd
          (.swap X.boundary.1 Y.boundary.1) (.refl (prod a).boundary.1) o)).symm
        obtain ⟨⟨i, k⟩, rfl⟩ := (bijective_place a).2 o
        have hi := hk i.succ.succ i.succ.succ (Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)) k k rfl
        have ho : (BoundaryIso.assoc X.boundary.1 Y.boundary.1 (prod a).boundary.1).intervals
            (Fin.natAdd _ (place a i k)) = place (Fin.cons X (Fin.cons Y a)) i.succ.succ k :=
          Fin.ext (Nat.add_assoc _ _ _)
        exact (congrArg (fun o => ((existsUnique_permutation h).choose.intervals o).val) ho).trans
          ((congrArg Fin.val hi).trans (Nat.add_assoc _ _ _).symm)
  have e := tensorHom_strips (K := K) (d := d) (X := tensorObj (R := K) X Y)
    (X' := tensorObj (R := K) Y X) (.swap X.boundary.1 Y.boundary.1) (.refl (prod a).boundary.1)
  exact (strips_comp _ _).trans ((congrArg (fun e => (stripsIso (K := K) (d := d)
    (X := tensorObj (R := K) (tensorObj (R := K) X Y) (prod a))
    (Y := tensorObj (R := K) Y (tensorObj (R := K) X (prod a))) e).hom) key).trans
      ((strips_comp _ _).symm.trans (congrArg (· ≫ _) e.symm)))

end Permutations

/-- A map of D-branes gives a symmetric monoidal functor. -/
theorem exists_monoidal_mapBranes {L' : Type u} (f : L → L') :
    ∃ F : DGSymmetricMonoidalFunctor K (ModuliChains K d L) (ModuliChains K d L'),
      F.toFunctor = mapBranes f ∧ ∀ X Y, IsIso (F.μ X Y) :=
  ⟨mapBranesMonoidal f, rfl, fun X Y => inferInstanceAs (IsIso (branesUnion f X Y).hom)⟩

/-- The empty boundary type. -/
abbrev empty (K : Type u) (d : ℤ) (L : Type u) : ModuliChains K d L := ⟨OpenBoundary.empty L⟩

/-- Two copies of a disc without open boundaries.  Their exchange changes the sign in odd powers of
the determinant lines. -/
theorem tensorHom_self_eq_zero (hd : Odd d)
    (x : TwistedSimplex (det K d (empty K d L).boundary (empty K d L).boundary) 0 e)
    [SimplyConnectedSpace x.1.carrier] : tensorHom (R := K) (surface x) (surface x) = 0 := by
  have hf : surface x ∈ homDeg (R := K) (empty K d L) (empty K d L) _ :=
    SurfaceChains.surfaceChain_mem_of_simplyConnected x
  have h := braiding_naturality (R := K) hf hf
  have hb : (braiding (R := K) (empty K d L) (empty K d L)).hom = 𝟙 _ :=
    StrictUnitalDGSymmetricMonoidalCategory.braiding_unit (R := K) (empty K d L)
  have he : Odd ((((0 : ℕ) : ℤ) + d * (1 - ((empty K d L).boundary.1.numOpen : ℤ))) *
      (((0 : ℕ) : ℤ) + d * (1 - ((empty K d L).boundary.1.numOpen : ℤ)))) := by
    simpa using hd.mul hd
  rw [hb, Category.comp_id, Category.id_comp, Int.negOnePow_odd _ he, Units.neg_smul, one_smul] at h
  have h2 : (2 : K) • tensorHom (R := K) (surface x) (surface x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The closed unit disc. -/
theorem exists_tensorHom_self_eq_zero (hd : Odd d) (a : L) :
    ∃ f : empty K d L ⟶ empty K d L,
      (∀ c, ChainDGCategory.d (R := K) (empty K d L) (empty K d L) c ≠ f) ∧
        tensorHom (R := K) f f = 0 := by
  let D : SurfaceFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 0 :=
    freeSurface Canon.Models.CayleyDisc.Surface (fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, Set.univ_inter]
      exact ⟨Canon.Models.CayleyDisc.pole true, (Canon.Models.CayleyDisc.mem_boundary_iff _).2
        (Canon.Models.CayleyDisc.norm_centre true)⟩) (fun _ => a) (IsLocallyConstant.const a) 0
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hD : SimplyConnectedSpace D.toOpenClosed.carrier :=
    inferInstanceAs (SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1))
  obtain ⟨s, hs⟩ := TwistedSimplex.exists_ne_zero K d D.toOpenClosed
  let x : TwistedSimplex (det K d (empty K d L).boundary (empty K d L).boundary) 0 _ :=
    ⟨D.toOpenClosed, s⟩
  have : SimplyConnectedSpace x.1.carrier := hD
  exact ⟨surface x, SurfaceChains.boundary_ne_surfaceChain_of_simplyConnected zero_le_one hs,
    tensorHom_self_eq_zero hd x⟩

end StatementNotions.OpenModuli.ModuliUnionSanity

namespace Supplements.ModuliUnionSanity

open CategoryTheory ChainFactorization DGSymmetricMonoidalCategory StatementNotions.OpenModuli
open ModuliChains

universe u

/-- Strips that identify boundaries stay beside each other: their union joins the boundaries of each
factor to the same ones as before. -/
theorem tensorHom_stripsIso {L K : Type u} [Field K] [CharZero K] {d : ℤ}
    {X X' Y Y' : ModuliChains K d L} (e : BoundaryIso X.boundary.1 X'.boundary.1)
    (f : BoundaryIso Y.boundary.1 Y'.boundary.1) : tensorHom (R := K) (stripsIso e).hom
      (stripsIso f).hom = (stripsIso (X := tensorObj (R := K) X Y)
        (Y := tensorObj (R := K) X' Y') (e.union f)).hom :=
  tensorHom_strips e f

end Supplements.ModuliUnionSanity

end
