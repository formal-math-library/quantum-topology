/-
Gluing maps followed by cutting maps of one gluing.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attach.Exists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Attached
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Gluing and cutting along one circle

Let a field theory respect evaluations, have the words as spaces of spheres with two holes, let its
maps of gluings span and those of cuttings separate, and let gluing then cutting be cutting then
gluing in every commuting square.  Then a gluing followed by the cutting for another class is zero,
for the same class it is bijective, and the maps of one gluing for all classes together are
bijective.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory.HasExchange`: gluing then cutting in a square.
* `BordismPresentation.ModularFunctor.GraphTheory.HasSpanningGluings`,
  `HasSeparatingCuttings`: the two halves of the spanning property.

## Main results

* `BordismPresentation.ModularFunctor.GraphTheory.coglueMap_glueMap_eq_zero`.
* `BordismPresentation.ModularFunctor.GraphTheory.bijective_coglueMap_glueMap`.
* `BordismPresentation.ModularFunctor.GraphTheory.bijective_toModule_glueMap`.
-/

open scoped Manifold ContDiff DirectSum
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory TensorCat
open Set Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- In a square of gluings the two ways give one labelling. -/
theorem glueLab_square {β : Type*} {S T U : ParametrizedSurface} {a b : S.index}
    {a₁ c₁ b₁ d₁ : U.index} (G G' : Gluing S a b T) (A : Gluing U a₁ c₁ S) (B : Gluing U b₁ d₁ S)
    (hAa : A.keep a = b₁) (hAb : A.keep b = d₁) (hBa : B.keep a = a₁) (hBb : B.keep b = c₁)
    (hk : ∀ k, A.keep (G'.keep k) = B.keep (G.keep k)) (p q p' q' : β) (l : T.index → β) :
    glueLab A p' q' (glueLab G' p q l) = glueLab B p q (glueLab G p' q' l) := funext fun j => by
  rcases Labels.keep_cases A j with ⟨i, rfl⟩ | rfl | rfl
  · rw [Labels.glueLab_keep]
    rcases Labels.keep_cases G' i with ⟨k, rfl⟩ | rfl | rfl
    · rw [Labels.glueLab_keep, hk, Labels.glueLab_keep, Labels.glueLab_keep]
    · rw [Labels.glueLab_fst, hAa, Labels.glueLab_fst]
    · rw [Labels.glueLab_snd, hAb, Labels.glueLab_snd]
  · rw [Labels.glueLab_fst, ← hBa, Labels.glueLab_keep, Labels.glueLab_fst]
  · rw [Labels.glueLab_snd, ← hBb, Labels.glueLab_keep, Labels.glueLab_snd]

/-- Gluings which keep the circles alike give one labelling. -/
theorem glueLab_congr {β : Type*} {S T : ParametrizedSurface} {a b : S.index}
    (G G' : Gluing S a b T) (h : G'.keep = G.keep) (p q : β) (l : T.index → β) :
    glueLab G p q l = glueLab G' p q l := funext fun j => by
  rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [Labels.glueLab_keep, ← h, Labels.glueLab_keep]
  · rw [Labels.glueLab_fst, Labels.glueLab_fst]
  · rw [Labels.glueLab_snd, Labels.glueLab_snd]

/-- **A surface with a sphere with two holes and the two ways round**: the hole `1` is glued to
`a` or the hole `0` to `b`, and the square commutes after a push of the gluing. -/
theorem exists_attachedSquare {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) :
    ∃ (R U : ParametrizedSurface) (P : Union S R U) (Q : StandardSphere R 2) (G' : Gluing S a b T)
      (A : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inr (Q.order 1))) S)
      (B : Gluing U (P.indexEquiv.symm (.inr (Q.order 0))) (P.indexEquiv.symm (.inl b)) S)
      (H : C(unitInterval × T.surface.carrier, T.surface.carrier)),
      A.keep a = P.indexEquiv.symm (.inr (Q.order 0)) ∧
      A.keep b = P.indexEquiv.symm (.inl b) ∧ B.keep a = P.indexEquiv.symm (.inl a) ∧
      B.keep b = P.indexEquiv.symm (.inr (Q.order 1)) ∧
      (∀ k, A.keep (G'.keep k) = B.keep (G.keep k)) ∧
      (∀ k, B.keep (G.keep k) = P.indexEquiv.symm (.inl (G.keep k))) ∧ G'.keep = G.keep ∧
      (∀ s, Bijective fun y => H (s, y)) ∧ (∀ y, H (0, y) = y) ∧
      (∀ s j z, z ∈ Metric.closedBall (0 : ℂ) 1 → H (s, T.disc j z) = T.disc j z) ∧
      (∀ x ∈ S.body, G'.toFun x = H (1, G.toFun x)) ∧
      ∀ x ∈ U.body, G'.toFun (A.toFun x) = G.toFun (B.toFun x) := by
  obtain ⟨R, U, P, Q, G₁, G₂, K, H, h₁b, h₁a, h₁k, h₂b, h₂a, h₂k, hkeep, hH, hH0, hcap, htop,
    hsq⟩ := exists_attachedSphere (swapGluing G)
  refine ⟨R, U, P, Q, swapGluing K, swapGluing G₂, swapGluing G₁, H, h₂a, h₂b, h₁a, h₁b,
    fun k => ?_, fun k => h₁k _ (Labels.keep_ne_snd G k) (Labels.keep_ne_fst G k), hkeep, hH, hH0,
    hcap, htop, fun y hy => (hsq y hy).symm⟩
  show G₂.keep (K.keep k) = G₁.keep (G.keep k)
  rw [hkeep, show (swapGluing G).keep = G.keep from rfl,
    h₂k _ (Labels.keep_ne_snd G k) (Labels.keep_ne_fst G k),
    h₁k _ (Labels.keep_ne_snd G k) (Labels.keep_ne_fst G k)]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

namespace GraphTheory

variable (Th : GraphTheory C)

/-- In a commuting square of gluings, gluing and then cutting is cutting and then gluing. -/
def HasExchange : Prop :=
  ∀ {S T U : ParametrizedSurface} {a b : S.index} {a₁ c₁ b₁ d₁ : U.index}
    (G G' : Gluing S a b T) (A : Gluing U a₁ c₁ S) (B : Gluing U b₁ d₁ S),
    A.keep a = b₁ → A.keep b = d₁ → B.keep a = a₁ → B.keep b = c₁ →
    (∀ k, A.keep (G'.keep k) = B.keep (G.keep k)) →
    (∀ x ∈ U.body, G'.toFun (A.toFun x) = G.toFun (B.toFun x)) →
    ∀ (l : T.index → SimpleClass C) (p q p' q' : SimpleClass C) (c : q.out ⊗ p.out ⟶ 𝟙_ C)
      (f : p'.outᘁ ⟶ q'.out)
      (hl : glueLab A p' q' (glueLab G' p q l) = glueLab B p q (glueLab G p' q' l))
      (x : Th.space S (glueLab G' p q l)),
      Th.coglueMap G l p' q' f (Th.glueMap G' l p q c x) =
        Th.glueMap B _ p q c (congrLab (Th.space U) hl (Th.coglueMap A _ p' q' f x))

/-- The maps of every gluing span the space of the glued surface. -/
def HasSpanningGluings : Prop :=
  ∀ {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → SimpleClass C) (N : Submodule ℂ (Th.space T l)),
    (∀ p q c x, Th.glueMap G l p q c x ∈ N) → N = ⊤

/-- The maps of cutting along every gluing separate the space of the glued surface. -/
def HasSeparatingCuttings : Prop :=
  ∀ {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → SimpleClass C) (x : Th.space T l),
    (∀ p q f, Th.coglueMap G l p q f x = 0) → x = 0

/-- A gluing with the zero pairing gives zero. -/
theorem glueMap_zero (h : RespectsEval θ Th) {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → SimpleClass C) (p q : SimpleClass C) :
    Th.glueMap G l p q 0 = 0 := by
  rw [← zero_smul ℂ (0 : q.out ⊗ p.out ⟶ 𝟙_ C), Th.glueMap_smul h, zero_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A cutting with the zero morphism gives zero. -/
theorem coglueMap_zero (h : RespectsEval θ Th) {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → SimpleClass C) (p q : SimpleClass C) :
    Th.coglueMap G l p q 0 = 0 := by
  rw [← zero_smul ℂ (0 : p.outᘁ ⟶ q.out), Th.coglueMap_smul h, zero_smul]

variable {Th} [IsFusion ℂ C] (h : RespectsEval θ Th)
  (e : ∀ {R : ParametrizedSurface} (Q : StandardSphere R 2) (m : R.index → SimpleClass C),
    Th.space R m ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (m (Q.order k)).out)))
  (hex : Th.HasExchange)

include h e hex

/-- **A gluing followed by the cutting for another class is zero.** -/
theorem coglueMap_glueMap_eq_zero {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → SimpleClass C) {p q p' q' : SimpleClass C} (hp : p' ≠ p)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) (f : p'.outᘁ ⟶ q'.out) (x : Th.space S (glueLab G p q l)) :
    Th.coglueMap G l p' q' f (Th.glueMap G l p q c x) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [Th.glueMap_zero h]
    exact map_zero _
  rcases eq_or_ne f 0 with rfl | hf
  · rw [Th.coglueMap_zero h]
    rfl
  obtain ⟨R, U, P, Q, G', A, B, H, hAa, hAb, hBa, hBb, hk, -, hkG, hH, hH0, hcap, htop, hsq⟩ :=
    exists_attachedSquare G
  have hl₀ := glueLab_congr G G' hkG p q l
  rw [← Th.glueMap_pushed G G' hkG H hH hH0 hcap htop l p q c hl₀ x]
  have hl := glueLab_square G G' A B hAa hAb hBa hBb hk p q p' q' l
  rw [hex G G' A B hAa hAb hBa hBb hk hsq l p q p' q' c f hl]
  have := Th.subsingleton_space_attached P Q (e Q)
    (L := glueLab A p' q' (glueLab G' p q l)) (by
      rw [Labels.glueLab_snd A, ← hAa, Labels.glueLab_keep, Labels.glueLab_fst]
      obtain rfl := eq_dual_of_pairing_ne_zero hc
      obtain rfl : q' = SimpleClass.dual ℂ p' := by_contra fun h => hf (dual_hom_eq_zero h f)
      exact fun h => hp ((SimpleClass.dual_involutive ℂ).injective h))
  rw [Subsingleton.elim (Th.coglueMap A _ p' q' f _) 0]
  simp

variable (hspan : Th.HasSpanningGluings) (hsep : Th.HasSeparatingCuttings)

include hspan hsep

/-- **A gluing followed by the cutting for the same class is bijective.** -/
theorem bijective_coglueMap_glueMap {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → SimpleClass C) {p q : SimpleClass C}
    {c : q.out ⊗ p.out ⟶ 𝟙_ C} (hc : c ≠ 0) {f : p.outᘁ ⟶ q.out} (hf : f ≠ 0) :
    Bijective (Th.coglueMap G l p q f ∘ₗ Th.glueMap G l p q c) := by
  have hq := eq_dual_of_pairing_ne_zero hc
  obtain ⟨R, U, P, Q, G', A, B, H, hAa, hAb, hBa, hBb, hk, hBk, hkG, hH, hH0, hcap, htop, hsq⟩ :=
    exists_attachedSquare G
  have hl₀ := glueLab_congr G G' hkG p q l
  have hl := glueLab_square G G' A B hAa hAb hBa hBb hk p q p q l
  have hdim : Module.finrank ℂ (Th.space U (glueLab B p q (glueLab G p q l))) ≤
      Module.finrank ℂ (Th.space S (glueLab G p q l)) := by
    refine (Th.finrank_space_attached_le P Q (e Q) _).trans_eq (congrArg (fun m =>
      Module.finrank ℂ (Th.space S m)) (funext fun j => ?_))
    rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    · rw [← hBk, Labels.glueLab_keep]
    · rw [← hBa, Labels.glueLab_keep]
    · rw [Labels.glueLab_snd B, Labels.glueLab_snd]
  -- one term spans
  have hsurj : Surjective (Th.glueMap B (glueLab G p q l) p q c) := by
    refine LinearMap.range_eq_top.1 (hspan B _ _ fun r s d y => ?_)
    rcases eq_or_ne d 0 with rfl | hd
    · rw [Th.glueMap_zero h]
      exact Submodule.zero_mem _
    obtain rfl := eq_dual_of_pairing_ne_zero hd
    by_cases hr : r = p
    · subst r
      subst hq
      obtain ⟨z, rfl⟩ := exists_smul_pairing hc d
      rw [Th.glueMap_smul h]
      exact Submodule.smul_mem _ z ⟨y, rfl⟩
    · have := Th.subsingleton_space_attached P Q (e Q)
        (L := glueLab B r (SimpleClass.dual ℂ r) (glueLab G p q l)) (by
          rw [Labels.glueLab_fst B, ← hBb, Labels.glueLab_keep, Labels.glueLab_snd]
          exact fun h => hr ((SimpleClass.dual_involutive ℂ).injective (hq.symm.trans h)).symm)
      rw [Subsingleton.elim y 0]
      simp
  -- one term separates
  have hinj : Injective (Th.coglueMap A (glueLab G' p q l) p q f) := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
    refine hsep A _ y fun r s d => ?_
    rcases eq_or_ne d 0 with rfl | hd
    · rw [Th.coglueMap_zero h]
      rfl
    obtain rfl : s = SimpleClass.dual ℂ r := by_contra fun h => hd (dual_hom_eq_zero h d)
    by_cases hr : r = p
    · subst r
      subst hq
      obtain ⟨z, rfl⟩ := exists_smul_of_dual_hom hf d
      rw [Th.coglueMap_smul h, LinearMap.smul_apply, LinearMap.mem_ker.1 hy, smul_zero]
    · have := Th.subsingleton_space_attached P Q (e Q)
        (L := glueLab A r (SimpleClass.dual ℂ r) (glueLab G' p q l)) (by
          rw [Labels.glueLab_snd A, ← hAa, Labels.glueLab_keep, Labels.glueLab_fst]
          exact fun h => hr ((SimpleClass.dual_involutive ℂ).injective h))
      exact Subsingleton.elim _ _
  have hS := (congrLab (Th.space S) hl₀).finrank_eq
  have hU := (congrLab (Th.space U) hl).finrank_eq
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have h₂ := LinearMap.finrank_le_finrank_of_surjective hsurj
  have hB : Bijective (Th.glueMap B (glueLab G p q l) p q c) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hdim h₂)).2 hsurj,
      hsurj⟩
  have hA : Bijective (Th.coglueMap A (glueLab G' p q l) p q f) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm h₁ (by linarith))).1 hinj⟩
  have key : ⇑(Th.coglueMap G l p q f ∘ₗ Th.glueMap G l p q c) =
      Th.glueMap B (glueLab G p q l) p q c ∘ congrLab (Th.space U) hl ∘
        Th.coglueMap A _ p q f ∘ congrLab (Th.space S) hl₀ := funext fun x => by
    rw [LinearMap.comp_apply,
      ← Th.glueMap_pushed G G' hkG H hH hH0 hcap htop l p q c hl₀ x]
    exact hex G G' A B hAa hAb hBa hBb hk hsq l p q p q c f
      hl _
  rw [key]
  exact hB.comp ((congrLab (Th.space U) hl).bijective.comp
    (hA.comp (congrLab (Th.space S) hl₀).bijective))

/-- **The maps of a gluing for all classes are bijective together.** -/
theorem bijective_toModule_glueMap {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → SimpleClass C) (σ : SimpleClass C → SimpleClass C)
    (c : ∀ p, (σ p).out ⊗ p.out ⟶ 𝟙_ C) (hc : ∀ p, c p ≠ 0) :
    open Classical in
    Bijective (DirectSum.toModule ℂ (SimpleClass C) (Th.space T l) fun p =>
      Th.glueMap G l p (σ p) (c p)) := by
  classical
  set Φ := DirectSum.toModule ℂ (SimpleClass C) (Th.space T l) fun p =>
    Th.glueMap G l p (σ p) (c p)
  have hσ : σ = SimpleClass.dual ℂ := funext fun p => eq_dual_of_pairing_ne_zero (hc p)
  have hex' : ∀ p : SimpleClass C, ∃ f : p.outᘁ ⟶ (σ p).out, f ≠ 0 := fun p => by
    rw [hσ]
    refine ⟨(dualOutIso p).hom, fun h0 => SimpleClass.id_out_ne_zero (SimpleClass.dual ℂ p) ?_⟩
    rw [← (dualOutIso p).inv_hom_id, h0, Limits.comp_zero]
  choose f hf using hex'
  constructor
  · rw [injective_iff_map_eq_zero]
    refine fun x hx => DFinsupp.ext fun p => ?_
    have hp : Th.coglueMap G l p (σ p) (f p) ∘ₗ Φ =
        (Th.coglueMap G l p (σ p) (f p) ∘ₗ Th.glueMap G l p (σ p) (c p)) ∘ₗ
          DirectSum.component ℂ _ _ p := DirectSum.linearMap_ext ℂ fun i =>
            LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, Φ, DirectSum.toModule_lof]
      rcases eq_or_ne i p with rfl | hi
      · rw [DirectSum.component.lof_self]
      · rw [DirectSum.component.of, dif_neg hi, map_zero, map_zero,
          coglueMap_glueMap_eq_zero h e hex G l hi.symm]
    refine (bijective_coglueMap_glueMap h e hex hspan hsep G l (hc p) (hf p)).1 ?_
    rw [DirectSum.zero_apply, map_zero]
    refine (LinearMap.congr_fun hp x).symm.trans ?_
    rw [LinearMap.comp_apply, hx, map_zero]
  · refine LinearMap.range_eq_top.1 (hspan G l _ fun p q d y => ?_)
    rcases eq_or_ne d 0 with rfl | hd
    · rw [Th.glueMap_zero h]
      exact Submodule.zero_mem _
    obtain rfl : q = σ p := (eq_dual_of_pairing_ne_zero hd).trans (congrFun hσ p).symm
    obtain ⟨z, rfl⟩ := exists_smul_pairing (hc p) d
    rw [Th.glueMap_smul h]
    exact Submodule.smul_mem _ z
      ⟨DirectSum.lof ℂ _ (fun i => Th.space S (glueLab G i (σ i) l)) p y, by simp [Φ]⟩

end GraphTheory

end BordismPresentation.ModularFunctor

end
