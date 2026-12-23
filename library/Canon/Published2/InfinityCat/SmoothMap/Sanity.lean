import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.Export.Higher.RightAnodyne.Sanity
import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Published2.InfinityCat.SmoothMap
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Tests for smooth maps of simplicial sets

## Main results

* `smooth_iff_isPullback`: a map is smooth when the pullbacks of right anodyne maps along its base
  changes are right anodyne.
* `smooth_of_isPullback`, `smooth_comp`, `smooth_of_isIso`: smooth maps are stable under base change
  and composition, and isomorphisms are smooth.
* `smooth_of_leftFibrations`: left fibrations are smooth.
* `not_smooth_horn_one_zero`: the inclusion of the initial vertex of `Δ[1]` is not smooth.
* `smoothSimplicialMaps_eq_properMorphisms`: the smooth maps are the maps whose base changes
  preserve final maps.
-/

namespace Published2.SmoothMapSanity

universe u

open CategoryTheory Limits SSet Simplicial Opposite Export Export.RightAnodyneSanity

variable {X Y Z : SSet.{u}}

/-- The base change of a map over `Y` is a pullback of the map. -/
theorem isPullback_map_left (p : X ⟶ Y) {C D : Over Y} (i : C ⟶ D) :
    IsPullback ((Over.pullback p).map i).left (pullback.fst C.hom p) (pullback.fst D.hom p)
      i.left := by
  have w : ((Over.pullback p).map i).left ≫ pullback.fst D.hom p = pullback.fst C.hom p ≫ i.left :=
    pullback.lift_fst _ _ _
  have w' : ((Over.pullback p).map i).left ≫ pullback.snd D.hom p = pullback.snd C.hom p :=
    pullback.lift_snd _ _ _
  refine (IsPullback.of_bot ?_ w.symm (IsPullback.of_hasPullback D.hom p)).flip
  rw [w', Over.w i]
  exact IsPullback.of_hasPullback C.hom p

/-- A map is smooth exactly when the pullbacks of the right anodyne maps along its base changes are
right anodyne. -/
theorem smooth_iff_isPullback (p : X ⟶ Y) :
    smoothSimplicialMaps p ↔ ∀ ⦃A B A' B' : SSet.{u}⦄ (i : A ⟶ B) (i' : A' ⟶ B') (a : A' ⟶ A)
      (b : B' ⟶ B) (x : B' ⟶ X) (y : B ⟶ Y), IsPullback x b p y → IsPullback i' a b i →
        rightAnodyne i → rightAnodyne i' := by
  constructor
  · intro h A B A' B' i i' a b x y sq sq' hi
    let k : Over.mk (i ≫ y) ⟶ Over.mk y := Over.homMk i
    have hk := h k hi
    have sq₁ := isPullback_map_left p k
    let e := sq.flip.isoPullback
    have sq₂ : IsPullback (i' ≫ e.hom) a (pullback.fst y p) i :=
      IsPullback.of_iso sq' (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by simp [e]) (by simp)
    rw [rightAnodyne_eq_rlp_llp] at hk ⊢
    refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (sq₂.isoIsPullback _ _ sq₁) e ?_)).2 hk
    exact sq₂.isoIsPullback_hom_fst _ _ sq₁
  · intro h C D i hi
    exact h i.left _ _ _ (pullback.snd _ _) D.hom (IsPullback.of_hasPullback D.hom p).flip
      (isPullback_map_left p i) hi

/-- The base changes of a smooth map are smooth. -/
theorem smooth_of_isPullback {X' Y' : SSet.{u}} {p : X ⟶ Y} (hp : smoothSimplicialMaps p)
    {x : X' ⟶ X} {p' : X' ⟶ Y'} {y : Y' ⟶ Y} (sq : IsPullback x p' p y) :
    smoothSimplicialMaps p' :=
  (smooth_iff_isPullback p').2 fun _ _ _ _ i i' a b x' y' sq₁ sq₂ hi =>
    (smooth_iff_isPullback p).1 hp i i' a b (x' ≫ x) (y' ≫ y) (sq₁.paste_horiz sq) sq₂ hi

/-- A composite of smooth maps is smooth. -/
theorem smooth_comp {p : X ⟶ Y} {q : Y ⟶ Z} (hp : smoothSimplicialMaps p)
    (hq : smoothSimplicialMaps q) : smoothSimplicialMaps (p ≫ q) := by
  refine (smooth_iff_isPullback _).2 fun A B A' B' i i' a b x y sq₁ sq₂ hi => ?_
  have s := IsPullback.of_hasPullback q y
  have t := IsPullback.of_hasPullback (pullback.snd q y) i
  have sq : IsPullback x (s.lift (x ≫ p) b (by simpa using sq₁.w)) p (pullback.fst q y) :=
    IsPullback.of_bot (by simpa using sq₁) (by simp) s
  have sq' : IsPullback i' (t.lift (i' ≫ s.lift (x ≫ p) b (by simpa using sq₁.w)) a
      (by simpa using sq₂.w)) (s.lift (x ≫ p) b (by simpa using sq₁.w)) (pullback.fst _ i) :=
    IsPullback.of_bot (by simpa using sq₂) (by simp) t
  exact (smooth_iff_isPullback p).1 hp _ _ _ _ _ _ sq sq'
    ((smooth_iff_isPullback q).1 hq _ _ _ _ _ _ s t hi)

/-- An isomorphism is smooth. -/
theorem smooth_of_isIso (p : X ⟶ Y) [IsIso p] : smoothSimplicialMaps p := by
  refine (smooth_iff_isPullback _).2 fun A B A' B' i i' a b x y sq₁ sq₂ hi => ?_
  have : IsIso b := sq₁.isIso_snd_of_isIso
  have : IsIso a := sq₂.isIso_snd_of_isIso
  rw [(IsIso.eq_comp_inv b).2 sq₂.w]
  exact rightAnodyne_comp (rightAnodyne_comp (rightAnodyne_of_isIso a) hi) (rightAnodyne_of_isIso _)

/-- Left fibrations are smooth. -/
theorem smooth_of_leftFibrations {p : X ⟶ Y} (hp : leftFibrations p) : smoothSimplicialMaps p := by
  refine (smooth_iff_isPullback _).2 fun A B A' B' i i' a b x y sq₁ sq₂ hi C D q hq => ?_
  have hb : leftHornInclusions.rlp b := MorphismProperty.of_isPullback sq₁ hp
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  have h : leftAnodyne (opFunctor.map i') :=
    FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback (fun _ _ r hr =>
        (opEquivalence.toAdjunction.hasLiftingProperty_iff i r).2
          (hi _ (InfinityCat.isRightFibration_op hr)))
      (InfinityCat.isRightFibration_op hb) (sq₂.map opFunctor)
  exact (HasLiftingProperty.iff_of_arrow_iso_right i' (Arrow.isoMk (opEquivalence.unitIso.app C)
    (opEquivalence.unitIso.app D) (opEquivalence.unitIso.hom.naturality q).symm)).2
      ((opEquivalence.toAdjunction.hasLiftingProperty_iff i' _).1 (h _ hq.leftFibrations_opFunctor))

/-- The inclusion of the empty simplicial set is a right fibration. -/
theorem isRightFibration_bot : InfinityCat.IsRightFibration (⊥ : X.Subcomplex).ι := by
  intro n i hi σ₀ τ h
  have v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.const (n + 1) i _, by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    obtain ⟨k, hk⟩ := exists_ne i
    refine ⟨k, ?_⟩
    rintro (⟨j, hj⟩ | hj)
    · exact hk hj.symm
    · exact hk hj⟩
  exact (σ₀.app _ v).2.elim

/-- The inclusion of the initial vertex of `Δ[1]` is not smooth: the inclusion of the final vertex
is right anodyne, but not its base change. -/
theorem not_smooth_horn_one_zero :
    ¬ smoothSimplicialMaps (Λ[1, (0 : Fin 2)].ι : _ ⟶ (Δ[1] : SSet.{u})) := by
  intro h
  let i₀ : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ Δ[1] := Subcomplex.ι _
  let i₁ : (Λ[1, (1 : Fin 2)] : SSet.{u}) ⟶ Δ[1] := Subcomplex.ι _
  have hi : rightAnodyne (pullback.fst i₀ i₁) := (smooth_iff_isPullback _).1 h i₁ _ _ _ (𝟙 _) (𝟙 _)
    IsPullback.of_id_fst (IsPullback.of_hasPullback i₀ i₁) (rightAnodyne_horn 0 1 (by decide))
  have he : Subcomplex.range (pullback.fst i₀ i₁) ≤ ⊥ := by
    rintro m _ ⟨x, rfl⟩
    have h₀ := ((pullback.fst i₀ i₁).app m x).2
    have h₁ := ((pullback.snd i₀ i₁).app m x).2
    have hx : i₀.app m ((pullback.fst i₀ i₁).app m x) =
        i₁.app m ((pullback.snd i₀ i₁).app m x) := by
      rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
    change _ = ((pullback.snd i₀ i₁).app m x).1 at hx
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at h₀ h₁
    rw [← hx] at h₁
    obtain ⟨j, hj⟩ := h₀
    obtain ⟨k, hk⟩ := h₁
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hj hk
    exact (show ∀ j k y : Fin 2, y ≠ j → j ≠ 0 → y ≠ k → k ≠ 1 → False by decide) _ _ _
      (hj.1 0) hj.2 (hk.1 0) hk.2
  obtain ⟨e, -, -⟩ := exists_extension_of_rightAnodyne hi isRightFibration_bot
    (Subcomplex.lift _ he) (𝟙 _) (by rw [Subcomplex.lift_ι, Category.comp_id])
  exact (e.app (op ⦋0⦌) ⟨stdSimplex.const 1 0 _, by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨1, ?_⟩
    rintro (⟨k, hk⟩ | hk)
    · exact absurd (show (0 : Fin 2) = 1 from hk) (by decide)
    · exact absurd hk (by decide)⟩).2.elim

open MorphismProperty in
/-- A right anodyne map is a monomorphism. -/
theorem mono_of_rightAnodyne {i : X ⟶ Y} (hi : rightAnodyne i) : Mono i := by
  rw [rightAnodyne_eq_retracts_transfiniteCompositions] at hi
  have h : (coproducts.{u} InfinityCat.rightHornInclusions.{u}).pushouts ≤
      monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    rintro _ _ _ ⟨i, -⟩
    exact monomorphisms.infer_property _
  exact (retracts_monotone ((transfiniteCompositions_monotone h).trans
    (transfiniteCompositions_le _))).trans (retracts_le _) _ hi

/-- The smooth maps are the maps of `SSet.properMorphisms`: final maps are stable under base change
along them and their base changes. -/
theorem smoothSimplicialMaps_eq_properMorphisms :
    smoothSimplicialMaps.{u} = properMorphisms := by
  have e : rightAnodyne.{u} = SSet.rightHornInclusions.rlp.llp := by
    rw [rightAnodyne_eq_rlp_llp]
    congr 2
    ext A B f
    simp only [SSet.rightHornInclusions, MorphismProperty.iSup_iff]
    constructor
    · rintro @⟨n, i, hi⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact ⟨n, .mk k⟩
    · rintro ⟨n, ⟨k⟩⟩
      exact .mk k.succ (Fin.succ_ne_zero k)
  ext X Y p
  rw [smooth_iff_isPullback]
  constructor
  · rintro h A' B' A'' B'' u p' w u' p'' v sq₁ sq₂ ⟨C, i, q, hi, hq, rfl⟩
    have s := IsPullback.of_hasPullback p' q
    have w' : u' ≫ p' = (p'' ≫ i) ≫ q := by simpa using sq₂.w
    have t : IsPullback (s.lift u' (p'' ≫ i) w') p'' (pullback.snd p' q) i :=
      IsPullback.of_right (by simpa using sq₂) (by simp) s
    exact ⟨_, _, _, e ▸ h i _ _ _ _ _ (s.paste_horiz sq₁) t (e ▸ hi),
      MorphismProperty.of_isPullback s.flip hq, s.lift_fst _ _ w'⟩
  · intro h A B A' B' i i' a b x y sq₁ sq₂ hi
    obtain ⟨C, j, q, hj, hq, hjq⟩ := h x b y i' a i sq₁ sq₂ ⟨B, i, 𝟙 B, e ▸ hi,
      fun _ _ _ _ => inferInstance, Category.comp_id i⟩
    have : Mono i := mono_of_rightAnodyne hi
    have : Mono i' := sq₂.mono_fst_of_mono
    rw [← rlp_monomorphisms] at hq
    have := hq i' (.infer_property i')
    rw [e]
    exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty hjq) hj

end Published2.SmoothMapSanity
