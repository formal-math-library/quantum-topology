import Canon.Other.Proofs.Lemmas.StableHomotopy.ConeLoops
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap

/-!
# Exactness of the mapping cone sequence

Stable homotopy turns a map, the inclusion of its target in the cone, the boundary and the shift
of the map into an exact sequence. Hence cones of squares of stable equivalences are stably
equivalent and a cone is stably trivial in a degree where the map is onto and, one degree down,
one to one.

## Main results

* `Canon.StableHomotopy.Spectrum.exact_map_cofibreInclusion`: exactness at the target.
* `Canon.StableHomotopy.Spectrum.exact_cofibreInclusion_boundary`: exactness at the cone.
* `Canon.StableHomotopy.Spectrum.exact_cofibreBoundary_shiftMap`: exactness at the shifted source.
* `Canon.StableHomotopy.Spectrum.cofibreMap_mem`: the five lemma for cones.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F E' F' : Spectrum} {k : ℤ} {n m : ℕ}

/-- A class killed by a map has, at a stage of positive dimension, a loop with null image. -/
theorem exists_null_stage (φ : E ⟶ F) {c : E.StableHomotopyGroup k}
    (hc : stableHomotopyMap φ k c = 0) :
    ∃ (n m : ℕ) (h : ((m + 1 : ℕ) : ℤ) = n + k) (f : Ω^ (Fin (m + 1)) (E.space n) (E.base n)),
      StableHomotopyGroup.mk ⟨n, m + 1, h, f⟩ = c ∧
        GenLoop.Homotopic (mapLoop φ f) GenLoop.const := by
  obtain ⟨⟨n, m, h, g⟩, e, hj⟩ := exists_rep_null φ hc
  refine ⟨n + 1, m, by push_cast; omega, E.suspendLoop g,
    (Quot.sound (Step.suspend (⟨n, m, h, g⟩ : E.Representative k))).symm.trans e, ?_⟩
  rw [mapLoop_suspendLoop, ← suspendLoop_const]
  exact homotopic_suspendLoop hj

/-- A class of the cone with zero boundary has, at a stage of positive dimension, a loop with
null collapse. -/
theorem exists_null_collapse_stage (φ : E ⟶ F) {c : (cofibre φ).StableHomotopyGroup k}
    (hc : cofibreBoundary φ k c = 0) :
    ∃ (n m : ℕ) (h : ((m + 1 : ℕ) : ℤ) = n + k)
      (f : Ω^ (Fin (m + 1)) ((cofibre φ).space n) ((cofibre φ).base n)),
      StableHomotopyGroup.mk ⟨n, m + 1, h, f⟩ = c ∧
        GenLoop.Homotopic (collapseLoop φ f) GenLoop.const := by
  obtain ⟨a⟩ := c
  obtain ⟨j, hj⟩ : IsEventuallyNull (a.collapse φ) :=
    (congrArg isNullClass hc).mpr ⟨0, .refl _⟩
  have key : GenLoop.Homotopic (Representative.collapse φ (a.suspendIter j)).loop
      GenLoop.const := by
    obtain ⟨n, m, h, f, g, H, ef, eg⟩ := Representative.collapse_suspendIter φ a j
    rw [eg] at hj
    rw [ef]
    exact H.trans hj
  have e := StableHomotopyGroup.mk_suspendIter j a
  generalize a.suspendIter j = b at key e
  obtain ⟨n, m, h, g⟩ := b
  refine ⟨n + 1, m, by push_cast; omega, (cofibre φ).suspendLoop g,
    (Quot.sound (Step.suspend (⟨n, m, h, g⟩ : (cofibre φ).Representative k))).symm.trans e, ?_⟩
  refine (homotopic_collapseLoop_suspend φ g).trans ?_
  rw [← suspendLoop_const]
  exact homotopic_suspendLoop key

/-- An additive map reaches a value when it reaches it up to sign. -/
theorem exists_eq_of_eq_or_neg {A B : Type} [AddGroup A] [AddGroup B] (f : A →+ B) {a : A} {b : B}
    (h : f a = b ∨ f a = -b) : ∃ d, f d = b :=
  h.elim (fun h => ⟨a, h⟩) fun h => ⟨-a, by rw [map_neg, h, neg_neg]⟩

/-- A class of the target that dies in the cone comes from the source. -/
theorem exists_map_eq_of_cofibreInclusion_eq_zero (φ : E ⟶ F) (c : F.StableHomotopyGroup k)
    (hc : stableHomotopyMap (cofibreInclusion φ) k c = 0) :
    ∃ d, stableHomotopyMap φ k d = c := by
  obtain ⟨n, m, h, f, rfl, hf⟩ := exists_null_stage _ hc
  obtain ⟨e, he⟩ := exists_mapLoop_homotopic_adjointLoop φ f hf
  have h' : ((m + 2 : ℕ) : ℤ) = (1 + n : ℕ) + k := by push_cast at h ⊢; omega
  refine exists_eq_of_eq_or_neg (stableHomotopyHom φ k)
    (a := .mk ⟨1 + n, m + 2, h', e⟩) ?_
  rw [AddMonoidHom.mk'_apply]
  have ee : stableHomotopyMap φ k (.mk ⟨1 + n, m + 2, h', e⟩) = StableHomotopyGroup.mk
      (⟨1 + n, m + 2, h', F.adjointLoop firstHalf (by rintro t (rfl | rfl) <;> simp) f⟩ :
        F.Representative k) :=
    Quot.sound (Step.homotopic h' he)
  rw [ee]
  exact mk_adjointLoop_eq_or_neg h h' _ _ (by simp) f

/-- Exactness at the target. -/
theorem exact_map_cofibreInclusion (φ : E ⟶ F) (k : ℤ) :
    Function.Exact (stableHomotopyMap φ k) (stableHomotopyMap (cofibreInclusion φ) k) := by
  refine fun c => ⟨fun hc => exists_map_eq_of_cofibreInclusion_eq_zero φ c hc, ?_⟩
  rintro ⟨d, rfl⟩
  have e := congrArg (fun u => inducedMap u k d) (Q_comp_cofibreInclusion φ)
  simpa only [inducedMap_Q, stableHomotopyMap_comp, Function.comp_apply,
    stableHomotopyMap_trivialMap] using e

/-- Reading classes of a shift in the spectrum commutes with maps. -/
theorem ofShift_shiftMap (φ : E ⟶ F) (j : ℕ) (c : (E.shift j).StableHomotopyGroup k) :
    F.ofShift j k (stableHomotopyMap (shiftMap φ j) k c) =
      stableHomotopyMap φ (k - j) (E.ofShift j k c) := by
  obtain ⟨a⟩ := c
  rfl

/-- A class of the shifted source killed by the map is a boundary. -/
theorem exists_cofibreBoundary_eq_of_shiftMap_eq_zero (φ : E ⟶ F)
    (c : (E.shift 1).StableHomotopyGroup k) (hc : stableHomotopyMap (shiftMap φ 1) k c = 0) :
    ∃ d, cofibreBoundary φ k d = c := by
  obtain ⟨n, m, h, g, rfl, hg⟩ := exists_null_stage _ hc
  let g' : Ω^ (Fin (m + 1)) (E.space (1 + n)) (E.base (1 + n)) := g
  obtain ⟨K, hK0', hK1', hKb⟩ : ∃ K : C(I × (Fin (m + 1) → I), F.space (1 + n)),
      (∀ y, K (0, y) = φ.app (1 + n) (g' y)) ∧ (∀ y, K (1, y) = F.base (1 + n)) ∧
        ∀ u, ∀ y ∈ Cube.boundary (Fin (m + 1)), K (u, y) = F.base (1 + n) :=
    exists_cubeFamily hg
  let A : C(I × (Fin (m + 1) → I), CofibreSpace φ (1 + n)) :=
    ⟨fun p => coneTarget φ (1 + n) (K (σ p.1, p.2)), (coneTarget φ (1 + n)).continuous.comp
      (K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd))⟩
  let B : C(I × (Fin (m + 1) → I), CofibreSpace φ (1 + n)) :=
    ⟨fun p => coneMap φ (1 + n) (p.1, g' p.2), (coneMap φ (1 + n)).continuous.comp
      (continuous_fst.prodMk (g'.1.continuous.comp continuous_snd))⟩
  let L : Ω^ (Fin (m + 2)) ((cofibre φ).space (1 + n)) ((cofibre φ).base (1 + n)) :=
    gluedLoop A B
      (fun y => by
        show coneTarget φ (1 + n) (K (σ 1, y)) = coneMap φ (1 + n) (0, g' y)
        rw [unitInterval.symm_one, hK0', coneMap_zero])
      (fun y => by
        show coneTarget φ (1 + n) (K (σ 0, y)) = coneTarget φ (1 + n) (F.base (1 + n))
        rw [unitInterval.symm_zero, hK1'])
      (fun y => coneMap_one φ _)
      (fun u y hy => congrArg (coneTarget φ (1 + n)) (hKb _ y hy))
      (fun u y hy => (congrArg (fun x => coneMap φ (1 + n) (u, x)) (g'.2 y hy)).trans
        (coneMap_base φ u))
  have hL : ((m + 2 : ℕ) : ℤ) = (1 + n : ℕ) + k := by push_cast at h ⊢; omega
  have hcollapse : collapseLoop φ L =
      E.adjointLoop secondHalf (by rintro t (rfl | rfl) <;> simp) g' := by
    refine GenLoop.ext _ _ fun y => ?_
    show coneCollapse φ (1 + n) (if (y 0 : ℝ) ≤ 1 / 2 then A (firstHalf (y 0), Fin.tail y)
        else B (secondHalf (y 0), Fin.tail y)) =
      E.adjointApp (1 + n) (g' (Fin.tail y)) (secondHalf (y 0))
    by_cases hy : (y 0 : ℝ) ≤ 1 / 2
    · rw [if_pos hy]
      exact (coneCollapse_coneTarget φ _).trans
        (adjointApp_ends _ _ (.inl (secondHalf_of_le hy))).symm
    · rw [if_neg hy]
      exact coneCollapse_coneMap φ _ _
  refine exists_eq_of_eq_or_neg (cofibreBoundary φ k) (a := .mk ⟨1 + n, m + 2, hL, L⟩) ?_
  let ev : (E.shift 1).StableHomotopyGroup k →+ E.StableHomotopyGroup (k - ((1 : ℕ) : ℤ)) :=
    AddMonoidHom.mk' (E.ofShift 1 k) ofShift_add
  have hev : Function.Injective ev := (E.shiftHomotopyEquiv 1 k).injective
  refine (mk_adjointLoop_eq_or_neg (k := k - ((1 : ℕ) : ℤ)) (by push_cast at h ⊢; omega)
    (by push_cast at h ⊢; omega) secondHalf (by rintro t (rfl | rfl) <;> simp) (by simp) g').imp
      (fun e => hev ?_) fun e => hev ?_
  · rw [← hcollapse] at e
    exact e
  · rw [← hcollapse] at e
    rw [map_neg]
    exact e

/-- Exactness at the shifted source. -/
theorem exact_cofibreBoundary_shiftMap (φ : E ⟶ F) (k : ℤ) :
    Function.Exact (cofibreBoundary φ k) (stableHomotopyMap (shiftMap φ 1) k) := by
  refine fun c => ⟨exists_cofibreBoundary_eq_of_shiftMap_eq_zero φ c, ?_⟩
  rintro ⟨⟨n, m, h, f⟩, rfl⟩
  exact (Quot.sound (Step.homotopic h (homotopic_mapLoop_collapseLoop φ f))).trans (mk_const_eq h _)

/-- A class of the cone with zero boundary comes from the target. -/
theorem exists_cofibreInclusion_eq_of_boundary_eq_zero (φ : E ⟶ F)
    (c : (cofibre φ).StableHomotopyGroup k) (hc : cofibreBoundary φ k c = 0) :
    ∃ d, stableHomotopyMap (cofibreInclusion φ) k d = c := by
  obtain ⟨n, m, h, L, rfl, hL⟩ := exists_null_collapse_stage φ hc
  obtain ⟨f, hf⟩ := exists_mapLoop_cofibreInclusion_homotopic φ L hL
  have h' : ((m + 2 : ℕ) : ℤ) = (1 + n : ℕ) + k := by push_cast at h ⊢; omega
  refine exists_eq_of_eq_or_neg (stableHomotopyHom (cofibreInclusion φ) k)
    (a := .mk ⟨1 + n, m + 2, h', f⟩) ?_
  have ee : stableHomotopyMap (cofibreInclusion φ) k (.mk ⟨1 + n, m + 2, h', f⟩) =
      StableHomotopyGroup.mk (⟨1 + n, m + 2, h', _⟩ : (cofibre φ).Representative k) :=
    Quot.sound (Step.homotopic h' hf)
  rw [AddMonoidHom.mk'_apply, ee]
  exact mk_adjointLoop_eq_or_neg h h' _ _ (by simp) L

/-- Exactness at the cone. -/
theorem exact_cofibreInclusion_boundary (φ : E ⟶ F) (k : ℤ) :
    Function.Exact (stableHomotopyMap (cofibreInclusion φ) k) (cofibreBoundary φ k) := by
  refine fun c => ⟨exists_cofibreInclusion_eq_of_boundary_eq_zero φ c, ?_⟩
  rintro ⟨d, rfl⟩
  exact cofibreBoundary_inclusion φ d

variable (φ : E ⟶ F)

/-- The cone is trivial in a degree in which the map is onto and, one degree down, one to one. -/
theorem subsingleton_cofibre (hs : Function.Surjective (stableHomotopyMap φ k))
    (hi : Function.Injective (stableHomotopyMap φ (k - 1))) :
    Subsingleton ((cofibre φ).StableHomotopyGroup k) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have hb : cofibreBoundary φ k c = 0 := by
    apply (E.shiftHomotopyEquiv 1 k).injective
    show E.ofShift 1 k _ = E.ofShift 1 k 0
    apply hi
    refine (ofShift_shiftMap φ 1 _).symm.trans (Eq.trans ?_ (ofShift_shiftMap φ 1 0))
    rw [(exact_cofibreBoundary_shiftMap φ k _).2 ⟨c, rfl⟩, stableHomotopyMap_zero]
  obtain ⟨d, rfl⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero φ c hb
  obtain ⟨e, rfl⟩ := hs d
  exact (exact_map_cofibreInclusion φ k _).2 ⟨e, rfl⟩

/-- The inclusion of the target is one to one where the source is trivial. -/
theorem injective_cofibreInclusion (hE : Subsingleton (E.StableHomotopyGroup k)) :
    Function.Injective (stableHomotopyMap (cofibreInclusion φ) k) := by
  refine (injective_iff_map_eq_zero
    (stableHomotopyHom (cofibreInclusion φ) k)).2 fun c hc => ?_
  obtain ⟨d, rfl⟩ := exists_map_eq_of_cofibreInclusion_eq_zero φ c hc
  rw [Subsingleton.elim d 0, stableHomotopyMap_zero]

/-- The inclusion of the target is onto where the source is trivial one degree down. -/
theorem surjective_cofibreInclusion (hE : Subsingleton (E.StableHomotopyGroup (k - 1))) :
    Function.Surjective (stableHomotopyMap (cofibreInclusion φ) k) := fun c =>
  exists_cofibreInclusion_eq_of_boundary_eq_zero φ c
    ((E.shiftHomotopyEquiv 1 k).injective (hE.elim _ _))

/-- The inclusion of the target is bijective where the source is trivial in the same degree and
one degree down. -/
theorem bijective_cofibreInclusion (hE : Subsingleton (E.StableHomotopyGroup k))
    (hE₁ : Subsingleton (E.StableHomotopyGroup (k - 1))) :
    Function.Bijective (stableHomotopyMap (cofibreInclusion φ) k) :=
  ⟨injective_cofibreInclusion φ hE, surjective_cofibreInclusion φ hE₁⟩

/-- A commutative square of stable equivalences induces one of the cones. -/
theorem cofibreMap_mem {φ : E ⟶ F} {φ' : E' ⟶ F'} {a : E ⟶ E'} {b : F ⟶ F'}
    (w : φ ≫ b = a ≫ φ') (ha : stableEquivalences a) (hb : stableEquivalences b) :
    stableEquivalences (cofibreMap a b w) := by
  intro k
  let Φ : (cofibre φ).StableHomotopyGroup k →+ (cofibre φ').StableHomotopyGroup k :=
    stableHomotopyHom (cofibreMap a b w) k
  have sh : shiftMap φ 1 ≫ shiftMap b 1 = shiftMap a 1 ≫ shiftMap φ' 1 :=
    Hom.ext (funext fun n => congrFun (congrArg Hom.app w) (1 + n))
  refine ⟨(injective_iff_map_eq_zero Φ).2 fun c hc => ?_, fun c' => ?_⟩
  · have h0 : cofibreBoundary φ k c = 0 := by
      apply (shiftMap_mem ha 1 k).1
      rw [← cofibreBoundary_natural a b w, stableHomotopyMap_zero]
      exact (congrArg (cofibreBoundary φ' k) hc).trans (map_zero _)
    obtain ⟨d, rfl⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero φ c h0
    obtain ⟨e', he'⟩ := exists_map_eq_of_cofibreInclusion_eq_zero φ' (stableHomotopyMap b k d)
      ((stableHomotopyMap_square (cofibreInclusion_map a b w) k d).symm.trans hc)
    obtain ⟨e, rfl⟩ := (ha k).2 e'
    obtain rfl : stableHomotopyMap φ k e = d :=
      (hb k).1 ((stableHomotopyMap_square w k e).trans he')
    exact (exact_map_cofibreInclusion φ k _).2 ⟨e, rfl⟩
  · obtain ⟨e, he⟩ := (shiftMap_mem ha 1 k).2 (cofibreBoundary φ' k c')
    have hφ : stableHomotopyMap (shiftMap φ 1) k e = 0 := by
      apply (shiftMap_mem hb 1 k).1
      rw [stableHomotopyMap_zero, stableHomotopyMap_square sh, he]
      exact (exact_cofibreBoundary_shiftMap φ' k _).2 ⟨c', rfl⟩
    obtain ⟨d, rfl⟩ := exists_cofibreBoundary_eq_of_shiftMap_eq_zero φ e hφ
    have hp : cofibreBoundary φ' k (c' - Φ d) = 0 := by
      rw [map_sub, sub_eq_zero, ← he]
      exact (cofibreBoundary_natural a b w d).symm
    obtain ⟨l', hl'⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero φ' _ hp
    obtain ⟨l, rfl⟩ := (hb k).2 l'
    refine ⟨d + stableHomotopyMap (cofibreInclusion φ) k l, ?_⟩
    rw [stableHomotopyMap_add, stableHomotopyMap_square (cofibreInclusion_map a b w), hl']
    exact add_sub_cancel _ _

end Spectrum

end StableHomotopy

end Canon

end
