/-
Proof: subfactor planar algebras split into irreducible annular Temperley–Lieb modules.
-/
import Canon.PlanarAlgebra.AnnularTL.SubfactorAction.Statements
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Form
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Decomposition
import Canon.Subfactor.Extremal.Proofs
import Canon.Lemmas.Subfactor.ConstantTower
import Canon.Lemmas.Subfactor.TowerCentre
import Canon.Lemmas.Subfactor.TowerProjectionRanks
import Mathlib.Data.Countable.Basic

/-!
# Proof of the decomposition of subfactor planar algebras
-/

open scoped ENNReal
open Subfactor AnnularTL

universe u v w t

namespace PlanarAlgebraB

namespace Presentation

variable {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-- There are only countably many boundaries. -/
theorem countable_shadedObj : Countable ShadedObj :=
  Function.Injective.countable (f := fun a => match a with
    | .empty s => Sum.inl s
    | .marked k => Sum.inr (k : ℕ)) <| by
    rintro (s | k) (s' | k') h
    · exact congrArg ShadedObj.empty (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg ShadedObj.marked (PNat.coe_injective (Sum.inr.inj h))

/-- In a spherical C*-planar algebra the spaces at the boundaries split into pairwise orthogonal
irreducible submodules for annular Temperley–Lieb, finitely many non-zero at each boundary: the
decomposition of a family of inner product spaces under maps closed under composition and
adjoints. -/
theorem IsCStar.exists_irreducible_decomposition (hc : Φ.IsCStar) (hs : Φ.IsSpherical) :
    ∃ (J : Type) (W : J → ∀ a, Submodule ℂ (Φ.levelSpace a)),
      (∀ j, Φ.IsIrreducibleAnnularSubmodule (W j)) ∧
      (∀ i j, i ≠ j → ∀ (a : ShadedObj), ∀ x ∈ W i a, ∀ y ∈ W j a, Φ.levelForm x y = 0) ∧
      ∀ a : ShadedObj, {j | W j a ≠ ⊥}.Finite ∧ ⊤ ≤ ⨆ j, W j a := by
  classical
  have : ∀ k, Module.Finite ℂ (P k) := hc.2.1
  have fd : ∀ a, FiniteDimensional ℂ (Φ.levelSpace a) := fun a => inferInstance
  let core : ∀ a, InnerProductSpace.Core ℂ (Φ.levelSpace a) := fun a =>
    { inner := fun x y => Φ.levelForm y x
      conj_inner_symm := fun x y => (hc.levelForm_conj x y).symm
      re_inner_nonneg := fun x => by
        show 0 ≤ RCLike.re (Φ.levelForm x x)
        rcases eq_or_ne x 0 with rfl | hx
        · rw [(hc.isLinearMap_levelForm 0).map_zero, map_zero]
        · obtain ⟨r, hr, e⟩ := hc.levelForm_pos x hx
          rw [e, RCLike.ofReal_re]
          exact hr.le
      add_left := fun x y z => by
        show Φ.levelForm z (x + y) = Φ.levelForm z x + Φ.levelForm z y
        rw [hc.levelForm_conj (x + y) z, (hc.isLinearMap_levelForm z).map_add, star_add,
          ← hc.levelForm_conj, ← hc.levelForm_conj]
      smul_left := fun x y c => by
        show Φ.levelForm y (c • x) = starRingEnd ℂ c * Φ.levelForm y x
        rw [hc.levelForm_conj (c • x) y, (hc.isLinearMap_levelForm y).map_smul, smul_eq_mul,
          star_mul', ← hc.levelForm_conj]
        rfl
      definite := fun x h => by
        by_contra hx
        obtain ⟨r, hr, e⟩ := hc.levelForm_pos x hx
        exact hr.ne' (Complex.ofReal_eq_zero.1 (e.symm.trans h)) }
  let ng : ∀ a, NormedAddCommGroup (Φ.levelSpace a) := fun a => (core a).toNormedAddCommGroup
  let ip : ∀ a, InnerProductSpace ℂ (Φ.levelSpace a) := fun a =>
    InnerProductSpace.ofCore (core a).toCore
  let act : ∀ a b, AnnularTLTangle a b → Φ.levelSpace a →ₗ[ℂ] Φ.levelSpace b := fun a b T =>
    IsLinearMap.mk' _ (Φ.isLinearMap_annularMap T)
  have hadj : ∀ {a b} (T : AnnularTLTangle a b) (v : Φ.levelSpace a) (w : Φ.levelSpace b),
      inner ℂ (act a b T v) w = inner ℂ v (act b a T.adjoint w) := by
    intro a b T v w
    show Φ.levelForm w (Φ.annularMap T v) = Φ.levelForm (Φ.annularMap T.adjoint w) v
    rw [hc.levelForm_conj, hc.levelForm_annularMap hs, ← hc.levelForm_conj]
  obtain ⟨S, hirr, horth, hsum, hfin⟩ :=
    StarFamily.exists_orthogonal_decomposition (𝕜 := ℂ) (act := act)
      (fun {a b c} (g : AnnularTLTangle b c) (f : AnnularTLTangle a b) => g.comp f)
      (fun g f v => Φ.annularMap_comp g f v) AnnularTLTangle.id
      (fun a v => Φ.annularMap_id v)
      (fun {a b} (f : AnnularTLTangle a b) => f.adjoint) @hadj
  have : Countable ShadedObj := countable_shadedObj
  have hS : S.Countable := by
    refine (Set.countable_iUnion fun a => (hfin a).countable).mono fun W hW => ?_
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (hirr W hW).1
    exact Set.mem_iUnion.2 ⟨a, hW, ha⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.1 hS
  let e : S ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨Set.range f, fun j => (e.symm j).1, fun j => ?_, fun i j hij a x hx y hy => ?_,
    fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨hne, hinv, hmin⟩ := hirr _ (e.symm j).2
    refine ⟨fun a b T x hx => hinv T x hx, Function.ne_iff.1 hne, fun U hU hUW => ?_⟩
    exact (hmin U (fun a b T x hx => hU T x hx) hUW).imp_left fun h a => congrFun h a
  · have h := horth (e.symm i).2 (e.symm j).2
      (fun h => hij (e.symm.injective (Subtype.ext h))) a
    exact Submodule.isOrtho_iff_inner_eq.1 h.symm y hy x hx
  · refine ((hfin a).preimage (f := fun j => (e.symm j).1)
      (fun i _ j _ h => e.symm.injective (Subtype.ext h))).subset fun j hj => ⟨(e.symm j).2, hj⟩
  · rw [← hsum a]
    exact (Equiv.iSup_congr e.symm fun _ => rfl).ge

end Presentation

-- so that suprema of submodules are those of the statement, which does not see this structure
attribute [local instance 50] CompletePartialOrder.toSupSet in
/-- **Subfactor planar algebras split into irreducible annular Temperley–Lieb modules.**

Route: the maps of annular tangles are well defined because the kernels of a presentation are
stable under annular tangles and closed networks are scalars
(`Presentation.levelMap_insert_congr`); the annulus turned inside out is the adjoint by
sphericity and the cyclicity of the closure (`Presentation.IsCStar.levelForm_annularMap`); the
decomposition is that of finite-dimensional inner product spaces under maps closed under
composition and adjoints, by orthogonal complements and Zorn's lemma
(`StarFamily.exists_orthogonal_decomposition`); the planar algebra of a Jones tower is Jones's
Theorem 4.2.1 (`Subfactor.exists_presentation_relativeCommutant_proved`); the equal dimensions
are the Fourier transform of the tower (`Subfactor.Tower.exists_linearEquiv_relativeCommutant`)
and the pull-down property with the Temperley–Lieb relations
(`Subfactor.Tower.finrank_map_mulRight_e_of_le`). -/
theorem exists_orthogonal_decomposition_annularTL_proved :
    (∀ (L : ℕ → Type u) (P : ℕ → Type v) [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)]
      [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)]
      (incl : ∀ k, P k →ₐ[ℂ] P (k + 1)) (Φ : Presentation ℂ L P incl) (δ : ℝ),
      Φ.IsSubfactorPlanarAlgebra → 0 < δ → (∀ s, Φ.loopParameter s = (δ : ℂ)) →
      ((∀ (a b : ShadedObj) (T : AnnularTLTangle a b),
          IsLinearMap ℂ (Φ.annularMap T) ∧
          ∀ y, Φ.annularMap T ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ =
            ⟨Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y), Φ.levelMap_mem b _⟩) ∧
        (∀ (a b : ShadedObj) (T T' : AnnularTLTangle a b),
          T.IsIsotopic T' → Φ.annularMap T = Φ.annularMap T') ∧
        (∀ (a : ShadedObj) (x : Φ.levelSpace a),
          Φ.annularMap (AnnularTLTangle.id a) x = x) ∧
        (∀ (a b c : ShadedObj) (S : AnnularTLTangle b c) (T : AnnularTLTangle a b)
          (x : Φ.levelSpace a),
          Φ.annularMap (S.comp T) x = Φ.annularMap S (Φ.annularMap T x)) ∧
        (∀ (a b : ShadedObj) (T T' : AnnularTLTangle a b) (x : Φ.levelSpace a),
          T.IsCircleRemoval T' → Φ.annularMap T x = (δ : ℂ) • Φ.annularMap T' x)) ∧
      ((∀ a : ShadedObj, Module.Finite ℂ (Φ.levelSpace a) ∧
          (∀ y : Φ.levelSpace a, IsLinearMap ℂ fun x => Φ.levelForm x y) ∧
          (∀ x y : Φ.levelSpace a, Φ.levelForm y x = star (Φ.levelForm x y)) ∧
          ∀ x : Φ.levelSpace a, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : ℂ)) ∧
        (∀ s : Bool, Module.finrank ℂ (Φ.levelSpace (.empty s)) = 1) ∧
        ∀ (a b : ShadedObj) (T : AnnularTLTangle a b) (x : Φ.levelSpace a) (y : Φ.levelSpace b),
          Φ.levelForm (Φ.annularMap T x) y = Φ.levelForm x (Φ.annularMap T.adjoint y)) ∧
      ∃ (J : Type) (W : J → ∀ a, Submodule ℂ (Φ.levelSpace a)),
        (∀ j, Φ.IsIrreducibleAnnularSubmodule (W j)) ∧
        (∀ i j, i ≠ j → ∀ (a : ShadedObj), ∀ x ∈ W i a, ∀ y ∈ W j a, Φ.levelForm x y = 0) ∧
        ∀ a : ShadedObj, {j | W j a ≠ ⊥}.Finite ∧ ⊤ ≤ ⨆ j, W j a) ∧
    ∀ (H : Type t) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M → IsExtremal N M →
      ∀ δ : ℝ, 0 < δ → VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) →
      (∃ (B : Type t) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
      ∀ (B : Type w) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
        (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
          (fun k => relativeCommutant (T 0) (T k)) incl),
        Φ.IsSubfactorPlanarAlgebra ∧ (∀ s, Φ.loopParameter s = (δ : ℂ)) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x ∧
          Φ.toFun k (MonoidAlgebra.single (TangleB.box x) 1) = x) ∧
        (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
          (Φ.toFun k (MonoidAlgebra.single (TangleB.jonesE k i) 1) : B) = (δ : ℂ) • e i) ∧
        (∀ x : relativeCommutant (T 0) (T (levelIndex (.empty true))),
          x ∈ Φ.levelSpace (.empty true) ↔ (x : B) ∈ relativeCommutant (T 1) (T 1)) ∧
        (∀ (a : ShadedObj) (x y : Φ.levelSpace a),
          Φ.levelForm x y = (δ : ℂ) ^ a.weight *
            tr (star ((y : relativeCommutant (T 0) (T (levelIndex a))) : B) *
              ((x : relativeCommutant (T 0) (T (levelIndex a))) : B))) ∧
        (∀ k : ℕ, ∃ E' : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 1)))
            (relativeCommutant (T 0) (T (k + 1))) E' ∧
          ∀ x : relativeCommutant (T 0) (T (k + 1)), (Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).capLeft 1) : B) =
              (δ : ℂ) • E' x) ∧
        (∀ k : ℕ, ∃ d : ℕ, Module.finrank ℂ (relativeCommutant (T 0) (T k)) = d ∧
          Module.finrank ℂ (relativeCommutant (T 1) (T (k + 1))) = d ∧
          Set.finrank ℂ (Set.range fun x => Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).closeRight.addStrand 1)) = d ∧
          Set.finrank ℂ (Set.range fun x => Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).capLeft 1)) = d ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ k →
            Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
                (LinearMap.mulLeft ℂ (e i))) = d ∧
            Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
                (LinearMap.mulRight ℂ (e i))) = d) ∧
        ∃ (J : Type) (W : J → ∀ a, Submodule ℂ (Φ.levelSpace a)),
          (∀ j, Φ.IsIrreducibleAnnularSubmodule (W j)) ∧
          (∀ i j, i ≠ j → ∀ (a : ShadedObj), ∀ x ∈ W i a, ∀ y ∈ W j a, Φ.levelForm x y = 0) ∧
          ∀ a : ShadedObj, {j | W j a ≠ ⊥}.Finite ∧ ⊤ ≤ ⨆ j, W j a := by
  refine ⟨?_, ?_⟩
  · rintro L P _ _ _ _ _ incl Φ δ ⟨-, hc, hs⟩ _ hloop
    have : ∀ k, Module.Finite ℂ (P k) := hc.2.1
    refine ⟨⟨fun a b T => ⟨Φ.isLinearMap_annularMap T, Φ.annularMap_levelMap T⟩,
        fun a b T T' h => Φ.annularMap_eq_of_isotopic h, fun a x => Φ.annularMap_id x,
        fun a b c S T x => Φ.annularMap_comp S T x,
        fun a b T T' x h => hc.1.annularMap_circleRemoval h hloop x⟩,
      ⟨fun a => ⟨inferInstance, hc.isLinearMap_levelForm, hc.levelForm_conj, hc.levelForm_pos⟩,
        hc.1.finrank_levelSpace_empty, fun a b T x y => hc.levelForm_annularMap hs T x y⟩,
      hc.exists_irreducible_decomposition hs⟩
  · intro H _ _ _ N M hN hM hNM hext δ hδ hindex
    refine ⟨(exists_presentation_relativeCommutant_proved.{t, t} N M hN hM hNM hext δ hδ hindex).1,
      fun B _ _ _ _ T e tr hT => ?_⟩
    obtain ⟨incl, E', E, Φ, hincl, hE', hEk, hP, hs, hc, hbox, hE, hcap, -, htr, -⟩ :=
      (exists_presentation_relativeCommutant_proved N M hN hM hNM hext δ hδ hindex).2
        B T e tr hT
    have hone : tr 1 = 1 := hT.isAlgebraic.tr_one
    have hloop : Φ.loopParameter false = (δ : ℂ) := by
      rw [← Φ.rightTrace_one_one, htr, show ((1 : relativeCommutant (T 0) (T 1)) : B) = 1 from rfl,
        hone, pow_one, mul_one]
    have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    have hrel : ∀ k, Module.finrank ℂ (relativeCommutant (T 1) (T (k + 1))) =
        Module.finrank ℂ (relativeCommutant (T 0) (T k)) := by
      intro k
      rcases k with - | k
      · have hrank : ∀ j, Module.finrank ℂ (relativeCommutant (T j) (T j)) = 1 := fun j => by
          have := hT.isAlgebraic.nontrivial_relativeCommutant j j
          refine finrank_eq_one (1 : relativeCommutant (T j) (T j)) _root_.one_ne_zero fun w => ?_
          obtain ⟨c, hc'⟩ := Tower.exists_eq_smul_one_of_mem_relativeCommutant_self hT j _ w.2
          exact ⟨c, Subtype.ext hc'.symm⟩
        exact (hrank 1).trans (hrank 0).symm
      · obtain ⟨f⟩ := Tower.exists_linearEquiv_relativeCommutant hT.isAlgebraic
          (Nat.le_add_left 1 k)
        exact f.finrank_eq.symm
    refine ⟨incl, Φ, ⟨⟨hc.1.1, hc.1.2.1⟩, hc, hs⟩, fun s => (hs.loopParameter_eq_false s).trans hloop,
      fun k x => ⟨hincl k x, hbox k x⟩, hE, fun x => ⟨?_, fun hx => ?_⟩, fun a x y => ?_,
      fun k => ⟨E' (k + 1), hE' (k + 1), fun x => (hcap k x).1⟩,
      fun k => ⟨_, rfl, hrel k, ?_, ?_, fun i hi hik =>
        ⟨Tower.finrank_map_mulLeft_e_of_le hT.isAlgebraic hi hik,
          Tower.finrank_map_mulRight_e_of_le hT.isAlgebraic hi hik⟩⟩,
      hc.exists_irreducible_decomposition hs⟩
    · rintro ⟨y, rfl⟩
      have h : Φ.levelMap (.empty true) y = algebraMap ℂ _ (Φ.partitionFunction true y) :=
        Presentation.IsPlanar.toFun_one hP y
      rw [h]
      exact (relativeCommutant (T 1) (T 1)).algebraMap_mem _
    · obtain ⟨c, hc'⟩ := Tower.exists_eq_smul_one_of_mem_relativeCommutant_self hT 1 _ hx
      refine ⟨c • (1 : MonoidAlgebra ℂ (TangleB _ true 0 0)), Subtype.ext ?_⟩
      rw [hc']
      have h1 : Φ.levelMap (.empty true) (1 : MonoidAlgebra ℂ (TangleB _ true 0 0)) = 1 := by
        show Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (1 : MonoidAlgebra ℂ (TangleB _ true 0 0))) = 1
        rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
        exact Φ.toFun_of_one 1
      exact congrArg Subtype.val ((map_smul _ _ _).trans (congrArg (c • ·) h1))
    · have hpow : ((δ : ℂ)⁻¹) ^ padOffset a * (δ : ℂ) ^ levelIndex a = (δ : ℂ) ^ a.weight := by
        rw [show (δ : ℂ) ^ levelIndex a = (δ : ℂ) ^ padOffset a * (δ : ℂ) ^ a.weight by
          rw [← pow_add, padOffset_add_weight], inv_pow, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hδ0), one_mul]
      rw [hc.levelForm_eq, htr, hloop, ← mul_assoc, hpow]
      rfl
    · have key : Submodule.span ℂ (Set.range fun x : relativeCommutant (T 0) (T (k + 1)) =>
          Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.box x).closeRight.addStrand)) =
            LinearMap.range (incl k).toLinearMap := by
        refine le_antisymm (Submodule.span_le.2 ?_) ?_
        · rintro _ ⟨x, rfl⟩
          exact ⟨_, (Φ.map_addStrand k _).symm⟩
        · rintro _ ⟨y, rfl⟩
          have hy : Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _
              (TangleB.box (incl k y)).closeRight.addStrand) = (δ : ℂ) • incl k y := by
            refine Subtype.ext ?_
            rw [Φ.map_addStrand, hincl, (hcap k _).2, hincl, (hEk k).apply_eq_self y.2.2,
              SetLike.val_smul, hincl]
          rw [← inv_smul_smul₀ hδ0 ((incl k).toLinearMap y)]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy⟩)
      refine (show Module.finrank ℂ _ = _ from
        congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) key).trans ?_
      exact LinearMap.finrank_range_of_inj (Φ.incl_injective k)
    · have hle := (hE' (k + 1)).le
      have key : Submodule.span ℂ (Set.range fun x : relativeCommutant (T 0) (T (k + 1)) =>
          Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.box x).capLeft)) =
            (relativeCommutant (T 1) (T (k + 1))).toSubalgebra.toSubmodule.comap
              (relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.subtype := by
        refine le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_
        · rintro _ ⟨x, rfl⟩
          show (Φ.toFun (k + 1) _ : B) ∈ relativeCommutant (T 1) (T (k + 1))
          rw [(hcap k x).1]
          exact SMulMemClass.smul_mem _ ((hE' (k + 1)).apply_mem _ x.2).1
        · have hy' : Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.box y).capLeft) =
              (δ : ℂ) • y := by
            refine Subtype.ext ?_
            rw [(hcap k y).1, (hE' (k + 1)).apply_eq_self (x := (y : B)) hy, SetLike.val_smul]
          rw [← inv_smul_smul₀ hδ0 y]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy'⟩)
      refine (show Module.finrank ℂ _ = _ from
        congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) key).trans ?_
      exact (Submodule.comapSubtypeEquivOfLe
        (show (relativeCommutant (T 1) (T (k + 1))).toSubalgebra.toSubmodule ≤
          (relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule from fun _ hx => hle hx)
        ).finrank_eq.trans (hrel k)

end PlanarAlgebraB
