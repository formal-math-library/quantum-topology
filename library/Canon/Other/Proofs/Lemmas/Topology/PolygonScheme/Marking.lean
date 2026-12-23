import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.BoundaryMarking
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Runs
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.SimplyConnected

/-!
# The marking of a glued polygon

A separated polygon with a glued side gives a surface whose fundamental group is free on the
glued labels: the deck group of the scheme with free shifts. A run of the free rim lifts from a
sheet to its translate by the weight of the glued side where it begins, so the circles of the free
rim are the words of the cyclic order of the glued sides: a boundary marking.

## Main definitions

* `Canon.PolygonScheme.freeShift`: the scheme with free shifts.

## Main results

* `Canon.PolygonScheme.IsSeparated.nonempty_boundaryMarking`
-/

noncomputable section

open Set Metric Function
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures (tie)

namespace PolygonScheme

variable {α : Type} {G : Type*} (P : PolygonScheme Unit α G)

open scoped Classical in
/-- The scheme with the glued labels shifting by free generators. -/
def freeShift : PolygonScheme Unit α (FreeGroup P.GluedLabel) :=
  ⟨P.word, fun x =>
    if h : (x, true) ∈ P.word () ∧ (x, false) ∈ P.word () then FreeGroup.of ⟨x, h⟩ else 1⟩

/-- The inclusion of the free rim. -/
def rimIncl : C(P.freeRim, P.unshift.Realisation) := ⟨Subtype.val, continuous_subtype_val⟩

theorem weight_gluedSide (l : P.GluedLabel × Bool) :
    P.freeShift.weight (P.gluedSide l) = FreeGroup.mk [l] := by
  obtain ⟨⟨x, hx⟩, _ | _⟩ := l <;> simp [weight, gluedSide, freeShift, hx] <;> rfl

/-- The point of the first sheet over a corner. -/
def cornerLift (l : P.GluedLabel × Bool) : P.freeShift.Realisation :=
  P.freeShift.pt 1 () (polygonPoint (P.word ()).length (P.place l))

variable {P}

namespace IsSeparated

variable (hP : P.IsSeparated)
include hP

theorem freeShift : P.freeShift.IsSeparated := ⟨hP.nodup, hP.two_le, hP.separated⟩

theorem simplyConnectedSpace_freeShift : SimplyConnectedSpace P.freeShift.Realisation :=
  PolygonScheme.IsSeparated.simplyConnectedSpace (P := P.freeShift)
    (Equiv.refl P.GluedLabel) (fun x => Eq.trans (dif_pos x.2) rfl) hP.freeShift

theorem proj_cornerLift (l : P.GluedLabel × Bool) :
    P.freeShift.proj (P.cornerLift l) = P.rimIncl (hP.corner l) :=
  (hP.coe_corner l).symm

theorem proj_smul_cornerLift (g : FreeGroup P.GluedLabel) (l : P.GluedLabel × Bool) :
    P.freeShift.proj (g • P.cornerLift l) = P.rimIncl (hP.corner l) :=
  (P.freeShift.proj_smul g _).trans (hP.proj_cornerLift l)

/-- The monodromy of a path downstairs is the end of a lift. -/
theorem monodromy_eq {x y : P.freeShift.Realisation} (Γ : Path x y)
    {p q : P.unshift.Realisation} (γ : Path p q) (hx : P.freeShift.proj x = p)
    (hy : P.freeShift.proj y = q) (h : ∀ t, P.freeShift.proj (Γ t) = γ t) :
    hP.freeShift.isCoveringMap_proj.monodromy (.mk γ) ⟨x, hx⟩ = ⟨y, hy⟩ :=
  hP.freeShift.isCoveringMap_proj.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h)))

/-- A run lifts from a sheet to the sheet shifted by the weight of its first side. -/
theorem monodromy_runPath (g : FreeGroup P.GluedLabel) (l : P.GluedLabel × Bool) :
    hP.freeShift.isCoveringMap_proj.monodromy
        ((Path.Homotopic.Quotient.mk (hP.runPath l)).map P.rimIncl)
        ⟨g • P.cornerLift l, hP.proj_smul_cornerLift g l⟩ =
      ⟨(g * FreeGroup.mk [l]) • P.cornerLift (CyclicOrder.faceTurn hP.gluedOrder l),
        hP.proj_smul_cornerLift _ _⟩ := by
  set n := (P.word ()).length
  let Γ : Path (g • P.cornerLift l)
      ((g * FreeGroup.mk [l]) • P.cornerLift (CyclicOrder.faceTurn hP.gluedOrder l)) :=
    { toFun := fun t => P.freeShift.pt (g * FreeGroup.mk [l]) () (polygonPoint n (hP.runParam l t))
      continuous_toFun := (P.freeShift.continuous_pt _ ()).comp
        ((continuous_polygonPoint _).comp (by unfold runParam; fun_prop))
      source' := by
        have h := P.freeShift.pt_eq_of_isSide (i := ()) (j := ())
          (k := P.place (l.1, !l.2)) (l := P.place l) (a := P.gluedSide (l.1, !l.2))
          (P.isSide_place (l.1, !l.2))
          (by rw [flipSide_gluedSide, Bool.not_not]; exact P.isSide_place l)
          (s := 1) ⟨zero_le_one, le_rfl⟩ (g * FreeGroup.mk [l])
        rw [← flipSide_gluedSide, weight_flipSide, weight_gluedSide, mul_inv_cancel_right] at h
        rw [cornerLift, smul_pt, mul_one]
        simpa [runParam, n, PolygonScheme.freeShift] using h
      target' := by
        rw [cornerLift, smul_pt, mul_one]
        refine congrArg (P.freeShift.pt _ ()) ?_
        have h1 := hP.one_lt_gap (l.1, !l.2)
        rw [show P.place (CyclicOrder.faceTurn hP.gluedOrder l) =
          (P.place (l.1, !l.2) + hP.gap (l.1, !l.2)) % n from hP.place_next _]
        refine (polygonPoint_eq_polygonPoint_iff hP.length_pos.ne').2
          ⟨((P.place (l.1, !l.2) + hP.gap (l.1, !l.2)) / n : ℕ), ?_⟩
        rw [runParam, Icc.coe_one, one_mul, Int.cast_natCast, add_assoc,
          ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add,
          Nat.mod_add_div']
        congr 1
        omega }
  exact hP.monodromy_eq Γ ((hP.runPath l).map P.rimIncl.continuous) _ _ fun _ => rfl

/-- A number of runs lifts to the product of the weights of the sides where they begin. -/
theorem monodromy_arcs (hne : Nonempty (P.GluedLabel × Bool)) (l : P.GluedLabel × Bool) (m : ℕ) :
    hP.freeShift.isCoveringMap_proj.monodromy (((hP.runs hne).arcs l m).map P.rimIncl)
        ⟨P.cornerLift l, hP.proj_cornerLift l⟩ =
      ⟨FreeGroup.mk ((List.range m).map fun k => (CyclicOrder.faceTurn hP.gluedOrder)^[k] l) •
          P.cornerLift ((CyclicOrder.faceTurn hP.gluedOrder)^[m] l),
        hP.proj_smul_cornerLift _ _⟩ := by
  induction m with
  | zero =>
    refine (congrFun hP.freeShift.isCoveringMap_proj.monodromy_refl _).trans (Subtype.ext ?_)
    simp [← FreeGroup.one_eq_mk]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← FreeGroup.mul_mk]
    have key : ∀ {z} (h : z = (CyclicOrder.faceTurn hP.gluedOrder) ((CyclicOrder.faceTurn
        hP.gluedOrder)^[m] l)),
        hP.freeShift.isCoveringMap_proj.monodromy
          (((((hP.runs hne).arcs l m).trans (.mk ((hP.runs hne).arc _))).cast rfl
            (congrArg (hP.runs hne).point h)).map P.rimIncl) ⟨P.cornerLift l,
              hP.proj_cornerLift l⟩ =
        ⟨(FreeGroup.mk ((List.range m).map fun k => (CyclicOrder.faceTurn hP.gluedOrder)^[k] l) *
          FreeGroup.mk [(CyclicOrder.faceTurn hP.gluedOrder)^[m] l]) • P.cornerLift z,
          hP.proj_smul_cornerLift _ _⟩ := by
      rintro _ rfl
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      generalize (hP.runs hne).arcs l m = r at ih ⊢
      induction r using Path.Homotopic.Quotient.ind with | mk q => ?_
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans]
      refine (hP.freeShift.isCoveringMap_proj.monodromy_trans_apply _ _ _).trans ?_
      exact (congrArg _ ih).trans (hP.monodromy_runPath _ _)
    exact key (iterate_succ_apply' _ m l)

/-- A separated polygon with a glued side gives a marked surface. -/
theorem nonempty_boundaryMarking (l₀ : P.GluedLabel × Bool) :
    Nonempty (BoundaryMarking P.rimIncl (hP.corner l₀)) := by
  classical
  let N := hP.gluedOrder
  have hne : Nonempty (P.GluedLabel × Bool) := ⟨l₀⟩
  have := hP.unshift.t2Space
  have hcov := hP.freeShift.isQuotientCoveringMap_proj
  have hsc := hP.simplyConnectedSpace_freeShift
  let base : (P.freeShift.proj ⁻¹' {P.rimIncl (hP.corner l₀)} : Set _) :=
    ⟨P.cornerLift l₀, hP.proj_cornerLift l₀⟩
  let equiv : FreeGroup P.GluedLabel ≃*
      FundamentalGroup P.unshift.Realisation (P.rimIncl (hP.corner l₀)) :=
    (MulEquiv.inv' (FreeGroup P.GluedLabel)).trans (hcov.fundamentalGroupEquiv base).symm
  let start : CyclicOrder.Circles N → P.GluedLabel × Bool := CyclicOrder.start N
  let up : ∀ j, Path (P.cornerLift l₀) (P.cornerLift (start j)) := fun _ =>
    PathConnectedSpace.somePath _ _
  let down : ∀ j, Path (P.rimIncl (hP.corner l₀)) (P.rimIncl (hP.corner (start j))) := fun j =>
    ((up j).map P.freeShift.continuous_proj).cast (hP.proj_cornerLift l₀).symm
      (hP.proj_cornerLift _).symm
  refine ⟨{
    gen := P.GluedLabel
    circles := CyclicOrder.Circles N
    fintype := Fintype.ofFinite _
    word := CyclicOrder.word N
    isBoundarySystem := CyclicOrder.isBoundarySystem N hP.sameCycle_gluedOrder
    equiv := equiv
    point := fun j => hP.corner (start j)
    loop := fun j => (hP.runs hne).loop (start j)
    path := fun j => .mk (down j)
    equiv_word := fun j => ?_
    mem_zpowers := fun j => (hP.runs hne).mem_zpowers_loop _
    loop_ne_one := fun j => (hP.runs hne).loop_ne_one _
    not_joined := fun j k hjk h => hjk ?_
    exists_joined := fun y _ => ?_ }⟩
  · set h := FreeGroup.mk ((List.range (CyclicOrder.size N j)).map (CyclicOrder.letter N j))
    have hw : (FreeGroup.mk (CyclicOrder.word N j))⁻¹ = h := by
      rw [CyclicOrder.word, ← FreeGroup.inv_mk, inv_inv]
    show (hcov.fundamentalGroupEquiv base).symm
        (MulEquiv.inv' (FreeGroup P.GluedLabel) (FreeGroup.mk (CyclicOrder.word N j))) = _
    refine (MulEquiv.symm_apply_eq _).2 (Eq.symm ?_)
    refine hcov.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
    show (FreeGroup.mk (CyclicOrder.word N j))⁻¹ • P.cornerLift l₀ =
      (hP.freeShift.isCoveringMap_proj.monodromy _ base : P.freeShift.Realisation)
    rw [hw]
    have cov := hP.freeShift.isCoveringMap_proj
    refine Eq.symm ?_
    show (cov.monodromy ((((Path.Homotopic.Quotient.mk (down j)).trans
      (((hP.runs hne).loop (start j)).map P.rimIncl))).trans
        (Path.Homotopic.Quotient.mk (down j)).symm) base).1 = _
    have key : cov.monodromy (((hP.runs hne).loop (start j)).map P.rimIncl)
        ⟨P.cornerLift (start j), hP.proj_cornerLift _⟩ =
        ⟨h • P.cornerLift (start j), hP.proj_smul_cornerLift _ _⟩ := by
      have gen : ∀ {z : P.GluedLabel × Bool} (e : start j = z)
          (c : Quotient (hP.corner (start j)) (hP.corner z)),
          cov.monodromy (c.map P.rimIncl) ⟨P.cornerLift (start j), hP.proj_cornerLift _⟩ =
            ⟨h • P.cornerLift z, hP.proj_smul_cornerLift _ _⟩ →
          cov.monodromy ((c.cast rfl (congrArg hP.corner e)).map P.rimIncl)
            ⟨P.cornerLift (start j), hP.proj_cornerLift _⟩ =
            ⟨h • P.cornerLift (start j), hP.proj_smul_cornerLift _ _⟩ := by
        rintro _ rfl c hc
        rwa [Path.Homotopic.Quotient.cast_rfl_rfl]
      exact gen iterate_minimalPeriod.symm _ (hP.monodromy_arcs hne (start j) _)
    have hup : cov.monodromy (Path.Homotopic.Quotient.mk (down j)) base =
        ⟨P.cornerLift (start j), hP.proj_cornerLift _⟩ :=
      hP.monodromy_eq (up j) (down j) _ (hP.proj_cornerLift _) fun _ => rfl
    have hdown : cov.monodromy (Path.Homotopic.Quotient.mk (down j)).symm
        ⟨h • P.cornerLift (start j), hP.proj_smul_cornerLift _ _⟩ =
        ⟨h • P.cornerLift l₀, hP.proj_smul_cornerLift _ _⟩ :=
      hP.monodromy_eq (((up j).map (continuous_const_smul h)).symm) (down j).symm _
        (hP.proj_smul_cornerLift _ _) fun t => P.freeShift.proj_smul h _
    refine (congrArg Subtype.val (cov.monodromy_trans_apply _ _ base)).trans ?_
    refine (congrArg (fun e => (cov.monodromy _ e).1)
      ((cov.monodromy_trans_apply _ _ base).trans ((congrArg _ hup).trans key))).trans ?_
    exact congrArg Subtype.val hdown
  · rw [← Quotient.out_eq j, ← Quotient.out_eq k]
    exact _root_.Quotient.sound ((hP.runs hne).sameCycle_of_joined h)
  · obtain ⟨b, hb⟩ := (hP.runs hne).exists_joined y
    let c : CyclicOrder.Circles N := _root_.Quotient.mk _ b
    exact ⟨c, hb (start c) (_root_.Quotient.exact (_root_.Quotient.out_eq c))⟩

end IsSeparated

end PolygonScheme

end Canon
