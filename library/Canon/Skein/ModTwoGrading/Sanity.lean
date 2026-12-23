/-
Tests for the grading of the skein module by homology modulo two.
-/
import Canon.Skein.ModTwoGrading
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Manifold.Orientation.Euclidean
import Canon.Surface.Torus
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# Tests for `Skein.SkeinModule.gradedPart`

* The degree group is `H₁(M; ℤ/2)`: two elements of the fundamental group have one class exactly
  when they agree in the abelianisation modulo two.
* The decomposition: the parts are an internal direct sum; a link lies in the part of its class,
  and the empty link in degree zero.
* The degree of a knot is the class of its loop, and degrees add under disjoint union.
* A non-example: over `ℤ/3` at `A = -1` a link lies in no part of another degree.
* An example: in the solid torus the fibre has a non-trivial class and some knot has that class,
  so the part of that degree is not zero and the empty link is outside it.
-/

namespace Skein.ModTwoGradingSanity

open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
  (o : Manifold.Orientation I M) (x : M)

/-- The group of degrees is the abelianised fundamental group modulo two: two elements have the
same class exactly when their images there are equal. -/
theorem of_eq_of_iff_modN {X : Type*} [TopologicalSpace X] {p : X}
    (g h : FundamentalGroup X p) :
    ModTwoClass.of g = ModTwoClass.of h ↔
      ModN.mkQ 2 (Additive.ofMul (Abelianization.of g)) =
        ModN.mkQ 2 (Additive.ofMul (Abelianization.of h)) := by
  let q : FundamentalGroup X p →
      ModN (Additive (Abelianization (FundamentalGroup X p))) 2 :=
    fun a => ModN.mkQ 2 (Additive.ofMul (Abelianization.of a))
  have hadd : ∀ a b, q (a * b) = q a + q b := fun a b => by
    change ModN.mkQ 2 (Additive.ofMul (Abelianization.of (a * b))) = _
    rw [map_mul, ofMul_mul, map_add]
  constructor
  · intro e
    by_contra hne
    have : ¬∀ l : Module.Dual (ZMod 2) _, l (q g - q h) = 0 := fun hl =>
      hne (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 hl))
    obtain ⟨l, hl⟩ := not_forall.1 this
    let s : ZMod 2 → ℤˣ := fun a => if a = 0 then 1 else -1
    have hs : ∀ a b, s (a + b) = s a * s b := by decide
    have hs' : ∀ a b, s a = s b → a = b := by decide
    let α : FundamentalGroup X p →* ℤˣ :=
      MonoidHom.mk' (fun a => s (l (q a))) fun a b => by rw [hadd, map_add, hs]
    have hα : α g = α h := congrArg
      (fun v : ModTwoClass X p => (v : (FundamentalGroup X p →* ℤˣ) → ℤˣ) α) e
    exact hl (by rw [map_sub, hs' _ _ hα, sub_self])
  · intro e
    refine Subtype.ext (funext fun α => ?_)
    let a : Additive (Abelianization (FundamentalGroup X p)) →+ Additive ℤˣ :=
      MonoidHom.toAdditive (Abelianization.lift α)
    have ha : ∀ b, 2 • a b = 0 := fun b => Additive.toMul.injective (Int.units_sq _)
    exact congrArg Additive.toMul (congrArg (ModN.liftEquiv.symm ⟨a, ha⟩) e)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module is the direct sum of its homology degrees. -/
theorem isInternal [DecidableEq (ModTwoClass M x)] :
    DirectSum.IsInternal (SkeinModule.gradedPart o R A x) :=
  SkeinModule.isInternal_gradedPart o R A x

/-- The parts in two different degrees have only zero in common. -/
theorem disjoint_of_ne {v w : ModTwoClass M x} (hvw : v ≠ w) :
    Disjoint (SkeinModule.gradedPart o R A x v) (SkeinModule.gradedPart o R A x w) :=
  (SkeinModule.iSupIndep_gradedPart o R A x).pairwiseDisjoint hvw

/-- The empty link has the trivial class. -/
theorem mk_empty_mem :
    SkeinModule.mk o R A ∅ ∈ SkeinModule.gradedPart o R A x 1 := by
  simpa using SkeinModule.mk_mem_gradedPart o R A x (∅ : FramedLink I M)

/-- A knot freely homotopic to a loop `g` at the base point lies in the degree of the class of
`g`. -/
theorem mk_knot_mem {L : FramedLink I M} {c : C(Circle, M)} {g : FundamentalGroup M x}
    (hc : L.HasCores fun _ : Fin 1 => c) (hg : FundamentalGroup.RepresentsLoop g c) :
    SkeinModule.mk o R A L ∈ SkeinModule.gradedPart o R A x (ModTwoClass.of g) := by
  have h : L.modTwoClass x = ModTwoClass.of g :=
    (SkeinModule.prod_modTwoClassOf_eq x hc (γ := fun _ => g) fun _ => hg).symm.trans
      (Fin.prod_univ_one _)
  exact h ▸ SkeinModule.mk_mem_gradedPart o R A x L

/-- The degree of a disjoint union is the product of the degrees. -/
theorem mk_union_mem {L L' L'' : FramedLink I M} {v w : ModTwoClass M x}
    (hd : Disjoint (L : Set M) L') (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M))
    (hL : L.modTwoClass x = v) (hL' : L'.modTwoClass x = w) :
    SkeinModule.mk o R A L'' ∈ SkeinModule.gradedPart o R A x (v * w) := by
  rw [← hL, ← hL', ← FramedLink.modTwoClass_union hd hu x]
  exact SkeinModule.mk_mem_gradedPart o R A x L''

/-- The class of a link is not zero over `ℤ/3` at `A = -1`. -/
theorem mk_ne_zero (x : M) (L : FramedLink I M) : SkeinModule.mk o (ZMod 3) (-1) L ≠ 0 := by
  obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue o x 1
  intro h
  have h0 := hT L
  rw [h, map_zero] at h0
  rcases Int.units_eq_one_or (L.characterValue x 1) with e | e <;> rw [e] at h0 <;>
    exact absurd h0 (by decide)

/-- A link is outside the part of every degree other than its own class. -/
theorem mk_notMem_of_ne {L : FramedLink I M} {v : ModTwoClass M x} (hv : L.modTwoClass x ≠ v) :
    SkeinModule.mk o (ZMod 3) (-1) L ∉ SkeinModule.gradedPart o (ZMod 3) (-1) x v := fun h =>
  mk_ne_zero o x L (Submodule.disjoint_def.1 (disjoint_of_ne o x _ _ hv) _
    (SkeinModule.mk_mem_gradedPart o _ _ x L) h)

/-! ### The solid torus -/

/-- The orientation of the solid torus, disc first. -/
abbrev solidTorus :
    Manifold.Orientation ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle) :=
  (Manifold.Orientation.euclidean 2).prod Surface.circleOrientation

/-- The longitude of the solid torus through the centre of the disc. -/
def longitude : FundamentalGroup (EuclideanSpace ℝ (Fin 2) × Circle) (0, 1) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (FundamentalGroup.circleLoop
      ⟨fun θ : Circle => ((0 : EuclideanSpace ℝ (Fin 2)), θ), by fun_prop⟩))

/-- The longitude winds once around the solid torus. -/
theorem longitude_winding : Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.snd ((0 : EuclideanSpace ℝ (Fin 2)), 1) longitude) =
    Multiplicative.ofAdd 1 := by
  have h : FundamentalGroup.RepresentsLoop longitude
      (⟨fun θ : Circle => ((0 : EuclideanSpace ℝ (Fin 2)), θ), by fun_prop⟩ :
        C(Circle, EuclideanSpace ℝ (Fin 2) × Circle)) :=
    FundamentalGroup.representsLoop_fromPath _ _ fun _ => rfl
  have h2 := h.map (ContinuousMap.snd : C(EuclideanSpace ℝ (Fin 2) × Circle, Circle))
  exact ((Circle.representsLoop_iff _ _).1 h2).trans
    (congrArg Multiplicative.ofAdd Circle.degree_id)

/-- The longitude is not null-homologous modulo two. -/
theorem longitude_ne : ModTwoClass.of longitude ≠ 1 := by
  intro h
  have h1 := congrArg
    (fun v : ModTwoClass (EuclideanSpace ℝ (Fin 2) × Circle) (0, 1) =>
      (v : (_ →* ℤˣ) → ℤˣ) ((zpowersHom ℤˣ (-1)).comp
        ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
          (FundamentalGroup.map ContinuousMap.snd ((0 : EuclideanSpace ℝ (Fin 2)), 1))))) h
  have h2 : zpowersHom ℤˣ (-1 : ℤˣ) (Multiplicative.ofAdd 1) = 1 := by
    rw [← longitude_winding]
    exact h1
  exact absurd h2 (by decide)

/-- Some framed link of the solid torus has the class of the longitude; its class in the skein
module lies in that degree and in no other. -/
theorem exists_longitude_link :
    ∃ L : FramedLink ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle),
      SkeinModule.mk solidTorus (ZMod 3) (-1) L ∈
          SkeinModule.gradedPart solidTorus (ZMod 3) (-1) (0, 1) (ModTwoClass.of longitude) ∧
        SkeinModule.mk solidTorus (ZMod 3) (-1) L ∉
          SkeinModule.gradedPart solidTorus (ZMod 3) (-1) (0, 1) 1 ∧
        SkeinModule.mk solidTorus (ZMod 3) (-1) ∅ ∉
          SkeinModule.gradedPart solidTorus (ZMod 3) (-1) (0, 1) (ModTwoClass.of longitude) := by
  obtain ⟨b, hb, hv⟩ := FramedLink.exists_band_modTwoClass_eq (I := (𝓡 2).prod (𝓡 1))
    (by simp) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : Circle)) (ModTwoClass.of longitude)
  have hL := hv ⟨bandSet b, 1, b, hb, rfl⟩ rfl
  refine ⟨⟨bandSet b, 1, b, hb, rfl⟩, ?_, mk_notMem_of_ne _ _ (hL.trans_ne longitude_ne),
    mk_notMem_of_ne _ _ ?_⟩
  · rw [← hL]
    exact SkeinModule.mk_mem_gradedPart _ _ _ _ _
  · rw [FramedLink.modTwoClass_empty]
    exact longitude_ne.symm

end

end Skein.ModTwoGradingSanity
