import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.PortChart
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningAbsorb
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningMiddles
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningShape
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStars
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarPosition
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.UnitFraming

/-!
# States span the colourings of every shape

In a frame of a thickened graph the colourings of the shape of the states, one for each state at a
level, span the colourings of every shape in the thickening up to a level linear in theirs.

## Main statements

* `Canon.Skein.GraphModel.exists_isUnitFramed_colourings`: shapes in normal form, unit framed.
* `Canon.Skein.GraphModel.SpanningFrame.hasColourSpanning_of_span`: from states that span to the
  count of colourings of one shape.
* `Canon.Skein.GraphModel.hasColourSpanning`: the states of every thickened graph span.
-/

noncomputable section

open Set Function Submodule TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein.GraphModel

open RibbonSkeinModule (classIn classOver classOver_eq_classIn classIn_eq_classIn_map)

universe u v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [IsDomain R]
  [IsNoetherianRing R] [Linear R V] {K : Type*} [Field K] [Algebra R K]
  (C : SkeinColours V R)

omit [IsDomain R] [IsNoetherianRing R] in
/-- Each shape in the thickening has a unit framed shape in normal form with thin lanes whose
colourings have the classes of its colourings. -/
theorem exists_isUnitFramed_colourings [T2Space M] [CompactSpace M] {n : ℕ}
    (X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) (𝓡 3) Γ.regionOpens) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (m : Γ.Edge → ℕ) (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) (𝓡 3) M),
      Γ.IsUnitFramed Y.1 m ρ ∧ Y.1.image ⊆ Γ.regionOpens ∧
      ∀ N T, X.IsColouring C.lvl N T → ∃ T', Y.IsColouring C.lvl N T' ∧
        ∃ hT' : T'.1.image ⊆ Γ.regionOpens,
          classOver (o.restrict Γ.regionOpens) R K T = classIn o R K Γ.regionOpens T' hT' := by
  have hX : (pieceGraph X).1.image ⊆ Γ.regionOpens := image_pieceGraph_subset X
  obtain ⟨h, hs, hi, hm, hiso, m, hnf⟩ := Γ.exists_isNormalForm (pieceGraph X) hX hρ hρ1
  have hsub : ((pieceGraph X).map hs hi hm).1.image ⊆ Γ.regionOpens :=
    ((pieceGraph X).1.image_map hs hi hm).trans_subset
      (image_subset_iff.2 fun x hx => hiso.mapsTo (hX hx))
  refine ⟨m, ((pieceGraph X).map hs hi hm).rescale hnf.isScaling_unitFactor,
    hnf.isUnitFramed_rescale ((abs_of_pos hρ).trans_le hρ1),
    (EmbeddedRibbonGraph.image_rescale _ _).trans_subset hsub, ?_⟩
  rintro N _ ⟨f, g, hf, rfl⟩
  refine ⟨(((pieceGraph X).map hs hi hm).rescale hnf.isScaling_unitFactor).recolour f g,
    ⟨f, g, hf, rfl⟩, ?_, ?_⟩
  · exact (EmbeddedRibbonGraph.recolour_image
      (((pieceGraph X).map hs hi hm).rescale hnf.isScaling_unitFactor).1 f g).trans_subset
      ((EmbeddedRibbonGraph.image_rescale _ hnf.isScaling_unitFactor).trans_subset hsub)
  have hX' : ((pieceGraph X).recolour f g).1.image ⊆ Γ.regionOpens :=
    (EmbeddedRibbonGraph.recolour_image (pieceGraph X).1 f g).trans_subset hX
  have hp : (pieceGraph (X.recolour f g)).1.HasPieces ((pieceGraph X).recolour f g).1
      ((pieceGraph X).recolour f g).1.loop ((pieceGraph X).recolour f g).1.edge
      ((pieceGraph X).recolour f g).1.coupon :=
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine (classOver_eq_classIn (X.recolour f g) hX' hp).trans ?_
  set T₂ := ((pieceGraph X).recolour f g).map hs hi hm
  have hT₂ : T₂.1.image ⊆ Γ.regionOpens :=
    (((pieceGraph X).recolour f g).1.image_map hs hi hm).trans_subset
      (image_subset_iff.2 fun x hx => hiso.mapsTo (hX' hx))
  refine (classIn_eq_classIn_map hiso _ hX' hs hi hm hT₂).trans ?_
  have hS : T₂.1.IsScaling fun a t => Γ.unitFactor (T₂.1.band a t) :=
    ⟨hnf.isScaling_unitFactor.smooth, hnf.isScaling_unitFactor.periodic,
      hnf.isScaling_unitFactor.pos⟩
  refine (RibbonSkeinModule.classIn_eq_classIn_rescale T₂ hT₂ hS).trans
    (RibbonSkeinModule.classIn_eq_of_hasPieces ?_ _ _)
  exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace SpanningFrame

variable (F : Γ.SpanningFrame)

/-- The classes of the states of a level with squares of identities. -/
def stateClasses (K : Type*) [Field K] [Algebra R K] (N : ℕ) :
    Set (K ⊗[R] RibbonSkeinModule (o.restrict Γ.regionOpens) R V) :=
  range fun x : Σ a : Γ.Edge → C.colours N,
      ∀ v, C.lineObject (F.colourLine C (fun e => (a e : C.Colour)) v) ⟶ 𝟙_ V =>
    classIn o R K Γ.regionOpens
      (F.colourState C (fun e => (x.1 e : C.Colour)) (fun _ => 𝟙 _) x.2)
      (F.image_stateGraph_subset _)

/-- States that span the colourings of every shape give colourings of the shape of states that
span, as many as there are states at each level. -/
theorem hasColourSpanning_of_span [MonoidalPreadditive V] [MonoidalLinear R V]
    (hRK : Injective (algebraMap R K))
    (hspan : ∀ (n : ℕ)
      (X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) (𝓡 3) Γ.regionOpens),
      ∃ c, ∀ N T, X.IsColouring C.lvl N T →
        classOver (o.restrict Γ.regionOpens) R K T ∈
          span K (F.stateClasses C K (c * (N + 1) + 1))) :
    Γ.HasColourSpanning K C := by
  classical
  choose ψ φ r hr hinv hψ hdual using fun s => C.exists_vertexBasis s
  choose z hz hzc using fun (N : ℕ) (x : C.State F.ends N) =>
    F.exists_isColouring_colourState (K := K) C (fun e => (x.1 e : C.Colour))
      (fun e => C.lvl_obj N _ (x.1 e).2) (fun _ => 𝟙 _) fun v => ψ _ (x.2 v)
  have key : ∀ L, F.stateClasses C K L ⊆
      span K (classOver (o.restrict Γ.regionOpens) R K '' range (z L)) := by
    rintro L _ ⟨⟨a, f⟩, rfl⟩
    refine span_le.2 ?_ (F.classIn_colourState_mem_span C (fun e => (a e : C.Colour)) hRK
      (fun v => ψ (F.colourLine C (fun e => (a e : C.Colour)) v)) (fun v => hψ _) f)
    rintro _ ⟨f', hf', rfl⟩
    choose j hj using hf'
    obtain rfl : (fun v => ψ _ (j v)) = f' := funext hj
    exact subset_span ⟨z L ⟨a, j⟩, ⟨_, rfl⟩, hzc L ⟨a, j⟩⟩
  refine ⟨F.ends, F.ends_spec, _, F.stateShape, 1, fun N => range (z (1 * (N + 1))),
    fun N => ⟨finite_range _, ?_⟩, fun N => ?_, fun n X => ?_⟩
  · show (range (z (1 * (N + 1)))).ncard ≤ _
    rw [← C.card_state F.ends (1 * (N + 1)), ← image_univ, ← ncard_univ]
    exact ncard_image_le finite_univ
  · rintro _ ⟨x, rfl⟩
    exact hz _ x
  · obtain ⟨c, hc⟩ := hspan n X
    refine ⟨c, fun N T hT => ?_⟩
    show _ ∈ span K (classOver (o.restrict Γ.regionOpens) R K '' range (z (1 * (_ + 1))))
    rw [one_mul]
    exact span_le.2 (key _) (hc N T hT)

omit [IsNoetherianRing R] in
/-- The colourings of a shape are combinations of states of a level linear in theirs. -/
theorem exists_span_stateClasses [T2Space M] [CompactSpace M]
    [MonoidalPreadditive V] [MonoidalLinear R V] (hRK : Injective (algebraMap R K))
    {n : ℕ} (X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) (𝓡 3) Γ.regionOpens) :
    ∃ c, ∀ N T, X.IsColouring C.lvl N T →
      classOver (o.restrict Γ.regionOpens) R K T ∈
        span K (F.stateClasses C K (c * (N + 1) + 1)) := by
  obtain ⟨m, Y, hY, -, hcl⟩ :=
    exists_isUnitFramed_colourings (K := K) C X F.lane_pos F.lane_le_one
  refine ⟨∑ e, m e, fun N T hT => ?_⟩
  obtain ⟨T', hT', hsub, hcls⟩ := hcl N T hT
  obtain ⟨f, g, hf, rfl⟩ := hT'
  have hlvl : ∀ s, C.lvl ((Y.1.recolour f g).strandColour s) ≤ N := by
    rintro (i | i) <;> exact hf _
  have hbound : ∀ e, m e * N ≤ (∑ e, m e) * (N + 1) + 1 := fun e =>
    (Nat.mul_le_mul (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
      (Nat.le_succ N)).trans (Nat.le_succ _)
  have hu : Γ.IsUnitFramed (Y.recolour f g).1 m F.lane := hY.recolour f g
  have hρ : |F.lane| ≤ F.lane := (abs_of_pos F.lane_pos).le
  rw [hcls]
  refine span_le.2 ?_ (F.classIn_mem_span_midHybrid C hRK hsub m hlvl hbound
    (fun e => ⟨_, F.isCollared_mid hu.isNormalForm hρ e⟩)
    (fun e => F.coupons_restrict_mid hu.isNormalForm e) fun e => ?_)
  · rintro _ ⟨H, hH, rfl⟩
    refine span_mono ?_ (IsMidHybrid.classIn_mem_span_states F C hH
      (F.exists_bottom_collar hu.isNormalForm hρ) (F.image_subset_cubes hu.isNormalForm hρ))
    rintro _ ⟨a, ha, φ, rfl⟩
    exact ⟨⟨fun e => ⟨a e, ha e⟩, φ⟩, rfl⟩
  · obtain ⟨l, r, pl, pr, ε, hε, hll, -, hpl, hpr, hl', hr', hcol, heq⟩ :=
      F.exists_rows hu F.lane_pos le_rfl e
    refine ⟨l, r, pl, pr, hpl, hpr, hl', hr', hll, fun x hx => ?_, ε, hε, heq⟩
    obtain ⟨i, hi⟩ := hcol x (List.mem_append_left _ hx)
    exact ⟨i, hi.symm⟩

include F in
/-- A thickened graph with a frame has states that span. -/
theorem hasColourSpanning [T2Space M] [CompactSpace M] [MonoidalPreadditive V]
    [MonoidalLinear R V] (hRK : Injective (algebraMap R K)) : Γ.HasColourSpanning K C :=
  F.hasColourSpanning_of_span C hRK fun _ X => F.exists_span_stateClasses C hRK X

end SpanningFrame

/-- The states of every thickened graph in a closed three-manifold span, for the colours of a
ribbon category linear over a Noetherian domain, with coefficients in a field containing it. -/
theorem hasColourSpanning [T2Space M] [CompactSpace M] [MonoidalPreadditive V]
    [MonoidalLinear R V] (Γ : GraphModel o) (hRK : Injective (algebraMap R K)) :
    Γ.HasColourSpanning K C :=
  (Γ.nonempty_spanningFrame).elim fun F => F.hasColourSpanning C hRK

end Canon.Skein.GraphModel

end
