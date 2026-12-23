/-
Tests for the degrees and the differential of chains on the moduli spaces of open surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Branes
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Morphisms
import Canon.Models.StatementNotions.OpenModuli.DiscMorphisms
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedDifferential
import Canon.StatementNotions.OpenModuli.ModuliDifferential

/-!
# Tests for chains on moduli spaces as a differential graded category

* The degree and the boundary of a family of surfaces.
* The identity is no boundary, and longer strips differ from it by one.
* Composition with a surface that does not vary carries a sign.
* Discs with one outgoing boundary have degree `0`, and the pairing has degree `d`.
* Surfaces without open boundaries commute up to a sign.
* Without D-branes there is only the empty surface.
* The functor that a map of D-branes gives respects degrees and the differential.
* It is the full subcategory of open–closed surfaces on the objects without a closed part.
-/

noncomputable section

namespace StatementNotions.OpenModuli.ModuliDifferentialSanity

universe u

open CategoryTheory ChainFactorization ChainDGCategory ModuliChains

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {n : ℕ} {X Y Z : ModuliChains K d L}

/-- The degree of a family with simply connected surfaces. -/
theorem surface_mem_homDeg (x : TwistedSimplex (coefficients X Y) n e)
    [SimplyConnectedSpace x.1.carrier] :
    surface x ∈ homDeg (R := K) X Y (n + d * (1 - Y.boundary.1.numOpen)) :=
  SurfaceChains.surfaceChain_mem_of_simplyConnected x

/-- The boundary of a family over an interval is its end minus its start. -/
theorem d_surface (x : TwistedSimplex (coefficients X Y) 1 e) :
    ChainDGCategory.d (R := K) X Y (surface x) =
      surface (x.comap (Fin.succAbove 0)) - surface (x.comap (Fin.succAbove 1)) :=
  SurfaceChains.boundary_surfaceChain_one x

/-- The identity is no boundary. -/
theorem d_ne_id (c : X ⟶ X) : ChainDGCategory.d (R := K) X X c ≠ 𝟙 X := by
  obtain ⟨x, hx⟩ := exists_isStrip K d 0 (.refl X.boundary.1)
  exact fun h => SurfaceChains.boundary_ne_surfaceChain hx.ne_zero
    (Orientation.isOne_toPair.2 hx.toOpen.isOne_one) c
      (h.trans (SurfaceChains.surfaceChain_eq_strips hx).symm)

/-- The identity is not zero. -/
theorem id_ne_zero : 𝟙 X ≠ 0 := fun h => d_ne_id (K := K) (0 : X ⟶ X) ((map_zero _).trans h.symm)

/-- Longer strips are not the identity, but differ from it by a boundary. -/
theorem exists_d_eq_surface_sub_id (h : X.boundary.1.numOpen ≠ 0) :
    ∃ (x : TwistedSimplex (coefficients X X) 0 0) (c : X ⟶ X), surface x ≠ 𝟙 X ∧
      ChainDGCategory.d (R := K) X X c = surface x - 𝟙 X := by
  obtain ⟨y, hy, hl⟩ := exists_isLongStrip K d X.boundary
  refine ⟨y.comap (Fin.succAbove 0), surface y,
    SurfaceChains.surfaceChain_ne_strips hy hl ⟨0, Nat.pos_of_ne_zero h⟩, ?_⟩
  exact (d_surface y).trans (congrArg (_ - ·) (SurfaceChains.surfaceChain_eq_strips hy))

/-- Composition with a surface that does not vary.  Its line changes places with the simplex over
which the earlier surfaces vary. -/
theorem surface_comp_surface_const {x : TwistedSimplex (coefficients X Y) n e}
    {y : TwistedSimplex (coefficients Y Z) 0 e'}
    {z : TwistedSimplex (coefficients X Z) n (e' + e)}
    (h : (y.comap fun _ => 0).IsComposite x z) :
    surface x ≫ surface y = (((e' * n).negOnePow : ℤ) : K) • surface z :=
  SurfaceChains.comp_surfaceChain_right h

/-- A surface that does not vary is a cycle. -/
theorem d_surface_eq_zero (x : TwistedSimplex (coefficients X Y) 0 e) :
    ChainDGCategory.d (R := K) X Y (surface x) = 0 :=
  SurfaceChains.boundary_surfaceChain x

/-- Discs with one outgoing boundary, such as the product, have degree `0`. -/
theorem discHom_mem_homDeg {D : SurfaceFamily X.boundary.1 Y.boundary.1 0}
    (hD : SimplyConnectedSpace D.carrier) (h : Y.boundary.1.numOpen ≤ 1) :
    discHom D hD h ∈ homDeg (R := K) X Y (d * (1 - Y.boundary.1.numOpen)) := by
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD
  let o := (SurfaceChains.exists_isStandard_detEquiv D.toOpenClosed h).choose
  have : SimplyConnectedSpace (TwistedSimplex.ofOriented (K := K) (d := d)
    ⟨D.toOpenClosed, o⟩ : TwistedSimplex (coefficients X Y) 0 _).1.carrier := hD
  have h := SurfaceChains.surfaceChain_mem_of_simplyConnected
    (TwistedSimplex.ofOriented (K := K) (d := d) ⟨D.toOpenClosed, o⟩)
  rwa [Nat.cast_zero, zero_add] at h

/-- The disc with two incoming boundaries, which pairs them: a cycle of degree `d`. -/
theorem exists_pairing (s t : L) : ∃ f : intervals K d ![s, t, s] ⟶ ⟨.empty L⟩,
    f ∈ homDeg (R := K) _ _ d ∧ ChainDGCategory.d (R := K) _ _ f = 0 ∧
      ∀ c, ChainDGCategory.d (R := K) _ _ c ≠ f := by
  obtain ⟨D, hD⟩ := exists_isPolygon (α := (intervals K d ![s, t, s]).boundary.1)
    (β := (OpenBoundary.empty L).1) (n := 0) (k := 1) rfl rfl
    ((Equiv.sumEmpty (Fin 2) (Fin 0)).trans (finSumFinEquiv (m := 1) (n := 1)).symm) ![s, t]
    (fun _ _ => rfl) (by rintro (i | i) (_ | _) <;> fin_cases i <;> rfl)
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD.simplyConnectedSpace
  obtain ⟨u, hu⟩ := TwistedSimplex.exists_ne_zero K d D.toOpenClosed
  let x : TwistedSimplex (coefficients (intervals K d ![s, t, s]) ⟨.empty L⟩) 0 _ := ⟨_, u⟩
  have : SimplyConnectedSpace x.1.carrier := hD.simplyConnectedSpace
  refine ⟨surface x, ?_, d_surface_eq_zero x,
    SurfaceChains.boundary_ne_surfaceChain_of_simplyConnected zero_le_one hu⟩
  have h := SurfaceChains.surfaceChain_mem_of_simplyConnected x
  rwa [Nat.cast_zero, zero_add, sub_zero, mul_one] at h

/-- Surfaces without open boundaries commute up to a sign. -/
theorem surface_comp_surface_comm (hX : X.boundary = .empty L)
    (x : TwistedSimplex (coefficients X X) 0 e) (y : TwistedSimplex (coefficients X X) 0 e') :
    surface x ≫ surface y = (((e * e').negOnePow : ℤ) : K) • (surface y ≫ surface x) := by
  rw [mul_comm e e']
  exact SurfaceChains.comp_surfaceChain_comm hX y x

/-- Without D-branes there is only the empty surface. -/
theorem existsUnique_eq_smul_id [IsEmpty L] (f : X ⟶ X) : ∃! r : K, f = r • 𝟙 X := by
  have h0 : (Submodule.span K {𝟙 X}).mkQ = 0 :=
    SurfaceChains.hom_ext (E := det K d X.boundary X.boundary) fun {n _} x => by
      have : IsEmpty x.1.carrier := ⟨fun p =>
        isEmptyElim (x.1.label ⟨_, (x.1.toOpen.nonempty_freeBoundary p).choose_spec.2⟩)⟩
      have hS : SurfaceFamily.IsStrip (.refl X.boundary.1) x.1.toOpen :=
        ⟨fun k b z => isEmptyElim (x.1.toOpen.incoming k b z), fun b p => isEmptyElim p⟩
      obtain ⟨s, hs⟩ := exists_isStrip_mk (K := K) (d := d) hS
      obtain ⟨r, hr⟩ := TwistedSimplex.exists_surfaceChain_eq_smul hs.ne_zero x.2
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [hr]
      refine Submodule.smul_mem _ r ?_
      cases n with
      | zero =>
        exact Submodule.mem_span_singleton.2
          ⟨1, (one_smul K _).trans (SurfaceChains.surfaceChain_eq_strips hs).symm⟩
      | succ n =>
        rw [SurfaceChains.surfaceChain_eq_zero_of_isStrip hs]
        exact Submodule.zero_mem _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1
    (LinearMap.congr_fun h0 f))
  exact ⟨r, hr.symm, fun s hs => smul_left_injective K id_ne_zero (hs.symm.trans hr.symm)⟩

/-- The functor that a map of D-branes gives respects degrees. -/
theorem mapBranes_map_mem {L' : Type u} (f : L → L') {m : ℤ} {c : X ⟶ Y}
    (hc : c ∈ homDeg (R := K) X Y m) : (mapBranes f).map c ∈ homDeg (R := K) _ _ m :=
  SurfaceChains.mapBranes_mem f hc

/-- The functor that a map of D-branes gives respects the differential. -/
theorem d_mapBranes_map {L' : Type u} (f : L → L') (c : X ⟶ Y) :
    ChainDGCategory.d (R := K) _ _ ((mapBranes f).map c) =
      (mapBranes f).map (ChainDGCategory.d (R := K) X Y c) :=
  SurfaceChains.boundary_mapBranes f c

/-- The category `O^d_Λ` is the full subcategory of `OC^d_Λ` whose objects have no closed part, with
the same degrees and the same differential. -/
theorem exists_full_faithful_functor (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    ∃ F : ModuliChains K d L ⥤ FurtherNotions.OpenClosedModuli.OpenClosedChains K d L,
      F.Full ∧ F.Faithful ∧ (∀ Z, (∃ X, F.obj X = Z) ↔ Z.boundary.numClosed = 0) ∧
        ∀ {X Y} (c : X ⟶ Y),
          (∀ m, F.map c ∈ homDeg (R := K) (F.obj X) (F.obj Y) m ↔ c ∈ homDeg (R := K) X Y m) ∧
            ChainDGCategory.d (R := K) _ _ (F.map c) = F.map (ChainDGCategory.d (R := K) X Y c) :=
  ⟨{ obj X := ⟨X.boundary.1⟩
     map c := c
     map_id X := (FurtherNotions.OpenClosedModuli.thin_open K d (.refl X.boundary.1)).symm
     map_comp {X Y Z} c c' := (LinearMap.congr_fun₂ (FurtherNotions.OpenClosedModuli.comp_open K d
      X.boundary Y.boundary Z.boundary) c' c).symm },
    ⟨fun c => ⟨c, rfl⟩⟩, ⟨fun h => h⟩,
    fun _ => ⟨fun ⟨X, h⟩ => h ▸ X.boundary.2, fun h => ⟨⟨⟨_, h⟩⟩, rfl⟩⟩,
    fun _ => ⟨fun _ => .rfl, rfl⟩⟩

end StatementNotions.OpenModuli.ModuliDifferentialSanity

namespace Supplements.ModuliDifferentialSanity

universe u

open AlgebraicTopology CategoryTheory ChainFactorization ChainDGCategory Module
open StatementNotions.OpenModuli StatementNotions.OpenModuli.ModuliChains

variable {L K : Type u} [Field K] [CharZero K] {d e : ℤ} {n : ℕ} {X Y : ModuliChains K d L}

/-- The degree of any family of surfaces: to the dimension of the simplex it adds `d` times the
Euler characteristic of the surfaces less the number of outgoing boundaries. -/
theorem surface_mem_homDeg_finrank (x : TwistedSimplex (coefficients X Y) n e) :
    surface x ∈ homDeg (R := K) X Y
      (n + d * (finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × x.1.carrier) ℤ ∅ 0) -
        finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × x.1.carrier) ℤ ∅ 1) -
          Y.boundary.1.numOpen)) := by
  by_cases h : x.2 = 0
  · obtain ⟨S, s⟩ := x
    obtain rfl : s = 0 := h
    exact (congrArg (· ∈ SurfaceChains.ofDegree _ _) (TwistedSimplex.surfaceChain_zero S)).mpr
      (zero_mem _)
  · have he : e = d * x.1.degree := by
      by_contra he
      exact h (Subtype.ext ((x.2 : x.1.detSections K d e).2 he))
    exact (congrArg (fun k : ℤ => surfaceChain x ∈ SurfaceChains.ofDegree _ (n + k)) he).mp
      (SurfaceChains.surfaceChain_mem x)

/-- The morphism of a family over a simplex is the chain of this simplex, and its boundary is the
alternating sum of the faces. -/
theorem surface_eq_mk_and_d_surface (x : TwistedSimplex (coefficients X Y) (n + 1) e) :
    surface x = SurfaceChains.mk (coefficients X Y) (.single ⟨n + 1, e, x⟩ 1) ∧
      ChainDGCategory.d (R := K) X Y (surface x) =
        ∑ i : Fin (n + 2), (-1 : K) ^ (i : ℕ) • surface (x.comap i.succAbove) :=
  ⟨rfl, SurfaceChains.boundary_surfaceChain x⟩

end Supplements.ModuliDifferentialSanity

end
