/-
Tests for the developing data of triangulations.
-/
import Canon.Lemmas.KnotResurgence.GluingEquations.FaceHolonomy
import Canon.Lemmas.Links3.ThreeDIndex.FigureEightReduction
import Canon.Lemmas.Links3.ThreeDIndex.LoopFlux
import Canon.Lemmas.ThreeDIndex.BoundingFlux
import Canon.Published3.ThreeDIndex.DevelopingData

/-!
# Tests for `Published3.DevelopingData`

* An equivariant map for a homomorphism of the fundamental group gives developing data: the loops
  around the edges are trivial.  All developing data of an oriented ideal triangulation arise so.
* The images of a cusp form an orbit; with trivial holonomy the data are the maps from the cusps.
* The lifts can be chosen so that the holonomy through a given face is trivial, and the holonomy on
  the cusps does not depend on the lifts.
* A normal loop on a cusp has as its holonomy a group element that fixes the image of the cusp, and
  the value at its cycle is that of the cocycle there.
* Examples: the figure-eight triangulation, with vertices on the projective line over the field with
  four elements, and with the holonomy in its first homology, where the meridian has the value one
  and the longitude zero. The edges give the relations of the knot group.
-/

namespace Published3.DevelopingDataSanity

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples Finset

/-- The images of the vertices at one cusp lie in one orbit. -/
theorem orbit_eq : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G X : Type*}
    [Group G] [MulAction G X] (D : DevelopingData T G X) {t t' : T.Tet} {a a' : Fin 4},
    T.cuspAt t a = T.cuspAt t' a' →
      MulAction.orbit G (D.vertex t a) = MulAction.orbit G (D.vertex t' a') := by
  intro M _ T G X _ _ D t t' a a' h
  refine congrArg (Quot.lift (fun x : T.Tet × Fin 4 => MulAction.orbit G (D.vertex x.1 x.2)) ?_) h
  rintro ⟨t, a⟩ ⟨t', a'⟩ ⟨f, rfl, ha, h⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only
  rw [← D.deck_smul_vertex f a ha, MulAction.orbit_smul]

/-- Every map from the cusps gives developing data with trivial holonomy. -/
theorem exists_vertex_eq : ∀ {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {G X : Type*}
    [Group G] [MulAction G X] (v : T.Cusp → X),
    ∃ D : DevelopingData T G X, D.deck = 1 ∧ ∀ t a, D.vertex t a = v (T.cuspAt t a) := by
  intro M _ T G X _ _ v
  refine ⟨⟨fun t a => v (T.cuspAt t a), 1, fun f b hb => ?_, fun x => ?_⟩, rfl, fun t a => rfl⟩
  · rw [Pi.one_apply, one_smul]
    exact congrArg v (Quot.sound ⟨f, rfl, hb, rfl⟩).symm
  · simp [deckHolonomy, sideHolonomy]

/-- An equivariant map from the vertices of the lifts of the tetrahedra, for a homomorphism of the
fundamental group, gives developing data. -/
theorem exists_of_hom : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G X : Type*}
    [Group G] [MulAction G X] {x₀ : M} (ρ : FundamentalGroup M x₀ →* G)
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (v : T.Tet → Fin 4 → X),
      (∀ f b, b ≠ (T.side (f, false)).2 → v (T.side (f, true)).1 (T.perm f b) =
        ρ (T.crossingLoop γ f) • v (T.side (f, false)).1 b) →
          ∃ D : DevelopingData T G X, D.vertex = v ∧
            ∀ f, D.deck f = (ρ (T.crossingLoop γ f))⁻¹ := by
  intro M _ T G X _ _ x₀ ρ γ v hv
  refine ⟨⟨v, fun f => (ρ (T.crossingLoop γ f))⁻¹, fun f b hb => ?_, fun x => ?_⟩, rfl,
    fun f => rfl⟩
  · rw [hv f b hb, inv_smul_smul]
  exact (exists_isPotential_of_hom ρ γ).choose_spec.deckHolonomy_eq_one x

/-- Developing data of an oriented ideal triangulation come from a homomorphism of the fundamental
group, after a change of the lifts. -/
theorem exists_hom : ∀ {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    {T : GluedTetrahedra M} {G X : Type*} [Group G] [MulAction G X] (D : DevelopingData T G X),
      T.IsOrientedIdeal → ∀ x₀ : M, ∃ (ρ : FundamentalGroup M x₀ →* G)
        (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (k : T.Tet → G),
          ∀ f, (D.changeLifts k).deck f = (ρ (T.crossingLoop γ f))⁻¹ := by
  intro M _ _ T G X _ _ D h x₀
  exact D.exists_hom h x₀

/-- When a face joins two different tetrahedra, the lift of the second one can be chosen as the
neighbour of the lift of the first. -/
theorem exists_deck_eq_one : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {G X : Type*} [Group G] [MulAction G X] (D : DevelopingData T G X) (f : T.Face),
    (T.side (f, false)).1 ≠ (T.side (f, true)).1 → ∀ k : T.Tet → G,
      k (T.side (f, false)).1 = 1 → k (T.side (f, true)).1 = D.deck f →
        (D.changeLifts k).deck f = 1 := by
  intro M _ T G X _ _ D f _ k h₁ h₂
  change k _ * D.deck f * (k _)⁻¹ = 1
  rw [h₁, h₂, one_mul, mul_inv_cancel]

/-- The holonomy on the cusps, measured by a cocycle, does not depend on the lifts. -/
theorem peripheralHolonomy_changeLifts : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A] (D : DevelopingData T G X)
    (k : T.Tet → G) (c : G → X → A) (hc : ∀ g h x, c (g * h) x = c g (h • x) + c h x),
      (D.changeLifts k).peripheralHolonomy c hc = D.peripheralHolonomy c hc := by
  intro M _ T G X A _ _ _ D k c hc
  have hone (x : X) : c 1 x = 0 := by simpa using hc 1 1 x
  have hinv (g : G) (x : X) : c g⁻¹ (g • x) = -c g x := by
    rw [eq_neg_iff_add_eq_zero, ← hc, inv_mul_cancel, hone]
  ext φ
  rw [← sub_eq_zero, ← LoopFlux.sum_sub_eq_zero φ.2 fun t a => c (k t) (D.vertex t a)]
  change ∑ f, ∑ a, φ.1 _ a _ • c (k _ * D.deck f * (k _)⁻¹) (k _ • D.vertex _ _) -
    ∑ f, ∑ a, φ.1 _ a _ • c (D.deck f) (D.vertex _ _) = _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun f _ => (sum_sub_distrib _ _).symm.trans (sum_congr rfl fun a _ => ?_)
  by_cases ha : a = (T.side (f, false)).2
  · rw [ha, φ.2.1]
    simp
  · rw [hc, hc, inv_smul_smul, hinv, D.deck_smul_vertex f a ha, ← smul_sub]
    abel_nf

/-- The holonomy on the cusps is zero for the cocycle of the differences of a function on `X`. -/
theorem peripheralHolonomy_sub : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A] (D : DevelopingData T G X)
    (u : X → A) hc, D.peripheralHolonomy (fun g x => u (g • x) - u x) hc = 0 := by
  intro M _ T G X A _ _ _ D u hc
  ext φ
  rw [AddMonoidHom.zero_apply, ← LoopFlux.sum_sub_eq_zero φ.2 fun t a => u (D.vertex t a)]
  refine sum_congr rfl fun f _ => sum_congr rfl fun a _ => ?_
  by_cases ha : a = (T.side (f, false)).2
  · rw [ha, φ.2.1]
    simp
  · dsimp only
    rw [D.deck_smul_vertex f a ha]

/-- The holonomy through a face, from its first side or from its second. -/
def through {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G X : Type*} [Group G]
    [MulAction G X] (D : DevelopingData T G X) (x : T.Face × Bool) : G :=
  if x.2 then (D.deck x.1)⁻¹ else D.deck x.1

/-- The holonomy of a normal loop on a cusp: the product of the holonomies through the faces that it
crosses. -/
def loopHolonomy {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G X : Type*} [Group G]
    [MulAction G X] (D : DevelopingData T G X) (L : T.CuspLoop) : G :=
  ((List.range (L.n + 1)).map fun i =>
    through D (LoopFlux.crossing L (Fin.ofNat (L.n + 1) i))).prod

/-- The holonomy of a normal loop fixes the image of its cusp, and the value at the cycle of the
loop is the value of the cocycle there. -/
theorem peripheralHolonomy_flux : ∀ {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A] (D : DevelopingData T G X)
    (L : T.CuspLoop) (c : G → X → A) (hc : ∀ g h x, c (g * h) x = c g (h • x) + c h x),
      loopHolonomy D L • D.vertex (L.step 0).1 ((L.step 0).2 0) =
          D.vertex (L.step 0).1 ((L.step 0).2 0) ∧
        D.peripheralHolonomy c hc ⟨LoopFlux.flux L, LoopFlux.flux_mem L⟩ =
          c (loopHolonomy D L) (D.vertex (L.step 0).1 ((L.step 0).2 0)) := by
  intro M _ T G X A _ _ _ D L c hc
  have hone (x : X) : c 1 x = 0 := by simpa using hc 1 1 x
  have hinv (g : G) (x : X) : c g⁻¹ x = -c g (g⁻¹ • x) := by
    rw [eq_neg_iff_add_eq_zero, ← hone x, ← mul_inv_cancel g, hc, add_comm]
  set p : Fin (L.n + 1) → X := fun i => D.vertex (L.step i).1 ((L.step i).2 0)
  set g : Fin (L.n + 1) → G := fun i => through D (LoopFlux.crossing L i)
  have hnext (i : Fin (L.n + 1)) : g i • p (i + 1) = p i ∧
      c (g i) (p (i + 1)) = if (LoopFlux.crossing L i).2 then
        -c (D.deck (LoopFlux.crossing L i).1) (D.vertex (T.side ((LoopFlux.crossing L i).1, true)).1
          (T.perm (LoopFlux.crossing L i).1
            ((T.perm (LoopFlux.crossing L i).1).symm ((L.step i).2 0))))
      else c (D.deck (LoopFlux.crossing L i).1)
        (D.vertex (T.side ((LoopFlux.crossing L i).1, true)).1
          (T.perm (LoopFlux.crossing L i).1 ((L.step i).2 0))) := by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (T.side.apply_symm_apply ((L.step i).1, (L.step i).2 3))
    change (T.side (LoopFlux.crossing L i)).1 = (L.step i).1 at e₁
    change (T.side (LoopFlux.crossing L i)).2 = (L.step i).2 3 at e₂
    have hne : (L.step i).2 0 ≠ (L.step i).2 3 := (L.step i).2.injective.ne (by decide)
    have hp : p (i + 1) = D.vertex (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1
        (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 0)) :=
      congrArg₂ D.vertex (Prod.ext_iff.1 (L.tet_step_succ i)).1 (L.vertex_step_succ i)
    have hp' : p i = D.vertex (T.side (LoopFlux.crossing L i)).1 ((L.step i).2 0) :=
      congrArg (D.vertex · _) e₁.symm
    change through D (LoopFlux.crossing L i) • _ = _ ∧
      c (through D (LoopFlux.crossing L i)) (p (i + 1)) = _
    rw [hp, hp', ← e₁, ← e₂]
    rw [← e₂] at hne
    generalize LoopFlux.crossing L i = x at *
    obtain ⟨f, _ | _⟩ := x
    · rw [neighbourSide_side_false, gluingPerm_side_false]
      exact ⟨D.deck_smul_vertex f _ hne, rfl⟩
    · rw [neighbourSide_side_true, gluingPerm_side_true]
      have h := D.deck_smul_vertex f ((T.perm f).symm ((L.step i).2 0)) fun e => hne (by
        rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
      have h' := (inv_smul_eq_iff.2 h.symm)
      refine ⟨h'.trans (by rw [Equiv.apply_symm_apply]), ?_⟩
      change c (D.deck f)⁻¹ _ = -c (D.deck f) _
      rw [hinv, h']
  have hprod (m : ℕ) :
      ((List.range m).map fun i => g (Fin.ofNat (L.n + 1) i)).prod • p (Fin.ofNat (L.n + 1) m) =
          p 0 ∧
        c ((List.range m).map fun i => g (Fin.ofNat (L.n + 1) i)).prod (p (Fin.ofNat (L.n + 1) m)) =
          ∑ i ∈ range m, c (g (Fin.ofNat (L.n + 1) i)) (p (Fin.ofNat (L.n + 1) i + 1)) := by
    induction m with
    | zero => exact ⟨by simp, by simpa using hone _⟩
    | succ m ih =>
      have e : Fin.ofNat (L.n + 1) (m + 1) = Fin.ofNat (L.n + 1) m + 1 := by
        simp [Fin.ext_iff, Fin.val_add]
      rw [List.prod_range_succ, mul_smul, hc, e, (hnext _).1, sum_range_succ, ih.2]
      exact ⟨ih.1, rfl⟩
  have h0 : Fin.ofNat (L.n + 1) (L.n + 1) = 0 := by simp
  refine ⟨(congrArg (_ • p ·) h0.symm).trans (hprod (L.n + 1)).1, ?_⟩
  refine Eq.trans ?_ ((hprod (L.n + 1)).2.symm.trans (congrArg (fun i => c _ (p i)) h0))
  rw [sum_range]
  refine (LoopFlux.sum_flux L fun f a =>
    c (D.deck f) (D.vertex (T.side (f, true)).1 (T.perm f a))).trans (sum_congr rfl fun i _ => ?_)
  rw [show Fin.ofNat (L.n + 1) (i : ℕ) = i by simp, (hnext i).2]

/-- Example: the figure-eight triangulation, its vertices on the projective line over the field with
four elements and its holonomy in the even permutations of the five points of that line.  The four
vertices of each tetrahedron are different. -/
theorem exists_figureEight :
    ∃ D : DevelopingData figureEight (alternatingGroup (Fin 5)) (Fin 5),
      D.vertex = FigureEightReduction.place :=
  ⟨⟨FigureEightReduction.place, FigureEightReduction.move, FigureEightReduction.move_smul_place,
    fun x => by
      rw [deckHolonomy, show Function.minimalPeriod (turnAtEdge figureEight) x = 6 from
        FigureEightReduction.minimalPeriod_eq x]
      revert x
      decide +kernel⟩, rfl⟩

/-- The edges of the figure-eight triangulation give the relations of the knot group between the
holonomies of the faces, for lifts that are neighbours through the first face. -/
theorem deck_figureEight : ∀ {G : Type*} [Group G] (D : DevelopingData figureEight G Unit),
    D.deck (0 : Fin 4) = 1 →
      D.deck (2 : Fin 4) * D.deck (1 : Fin 4) = D.deck (3 : Fin 4) * D.deck (2 : Fin 4) ∧
        D.deck (1 : Fin 4) * D.deck (3 : Fin 4) * (D.deck (1 : Fin 4))⁻¹ * D.deck (2 : Fin 4) =
          D.deck (3 : Fin 4) := by
  intro G _ D h0
  have h (x) : ((List.range 6).map fun i => sideHolonomy D.deck ((turnAtEdge figureEight)^[i] x).1
      (((turnAtEdge figureEight)^[i] x).2 2)).prod = 1 := by
    rw [← D.deckHolonomy_eq_one x, deckHolonomy,
      show Function.minimalPeriod (turnAtEdge figureEight) x = 6 from
        FigureEightReduction.minimalPeriod_eq x]
  have h₁ := h (false, 1)
  have h₂ := h (false, Equiv.swap 1 2)
  have h₁ : D.deck (2 : Fin 4) * ((D.deck (0 : Fin 4))⁻¹ * (D.deck (1 : Fin 4) *
      ((D.deck (2 : Fin 4))⁻¹ * (D.deck (0 : Fin 4) * ((D.deck (3 : Fin 4))⁻¹ * 1))))) = 1 := h₁
  have h₂ : D.deck (1 : Fin 4) * ((D.deck (0 : Fin 4))⁻¹ * (D.deck (3 : Fin 4) *
      ((D.deck (1 : Fin 4))⁻¹ * (D.deck (2 : Fin 4) * ((D.deck (3 : Fin 4))⁻¹ * 1))))) = 1 := h₂
  rw [h0] at h₁ h₂
  constructor
  · rw [← mul_inv_eq_one, ← h₁]
    group
  · rw [← mul_inv_eq_one, ← h₂]
    group

/-- Example: the holonomy of the figure-eight triangulation in the first homology of the complement
of the knot, the integers.  The meridian has the value one and the longitude, which bounds in the
complement, the value zero. -/
theorem peripheralHolonomy_figureEight :
    ∀ (D : DevelopingData figureEight (Multiplicative ℤ) Unit) hc,
      (∀ f : Fin 4, D.deck f = Multiplicative.ofAdd (![0, 1, 0, 1] f)) →
        D.peripheralHolonomy (fun g _ => g.toAdd) hc ⟨_, IndexExamples.meridianFlux_mem.1⟩ = 1 ∧
          D.peripheralHolonomy (fun g _ => g.toAdd) hc ⟨_, IndexExamples.boundingFlux_mem⟩ = 0 := by
  intro D hc hD
  have h (φ : figureEight.peripheralCycles) : D.peripheralHolonomy (fun g _ => g.toAdd) hc φ =
      ∑ f : Fin 4, ∑ a : Fin 4, φ.1 false a f * ![0, 1, 0, 1] f := by
    change ∑ f : Fin 4, ∑ a : Fin 4, φ.1 false a f • (D.deck f).toAdd = _
    simp only [hD, toAdd_ofAdd, smul_eq_mul]
  rw [h, h]
  decide +kernel

end Published3.DevelopingDataSanity
