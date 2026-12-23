import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Canon.Lemmas.TangleGeneral.Fibration.Cofree

/-!
# Gluing fibrations over two subcomplexes

A fibration with a trivial fibration of a second one onto its part over a subcomplex extends to a
trivial fibration with that part.  Two fibrations over subcomplexes covering a base with a common
part over their intersection glue to a fibration: both embed in the product of the base with a
cofree simplicial set, and every simplex of the base lies in one of the subcomplexes.

## Main results

* `TangleGeneral.Glued.exists_trivialFibration_extension`
* `TangleGeneral.Glued.exists_fibration_glue`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral.Glued

/-- A pair of simplices with the same image has a simplex in the pullback. -/
theorem exists_app_of_isPullback {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {k : C ⟶ D} (sq : IsPullback f g h k) {m : SimplexCategory} (b : B.obj (op m))
    (c : C.obj (op m)) (w : h.app (op m) b = k.app (op m) c) :
    ∃ a, f.app (op m) a = b ∧ g.app (op m) a = c :=
  Types.exists_of_isPullback (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op m))) b c w

variable {P : SSet.{u}}

/-- A mono onto the part of `Y` over a subcomplex is a base change. -/
theorem isPullback_of_range_eq {A Y : SSet.{u}} {L : P.Subcomplex} (g : A ⟶ Y) [Mono g]
    {p : A ⟶ (L : SSet.{u})} {q : Y ⟶ P} (w : g ≫ q = p ≫ L.ι)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (y : Y.obj n), q.app n y ∈ L.obj n →
      y ∈ (SSet.Subcomplex.range g).obj n) : IsPullback g p q L.ι := by
  refine ⟨⟨w⟩, ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
  have hs : SSet.Subcomplex.range s.fst ≤ SSet.Subcomplex.range g := by
    rintro n _ ⟨z, rfl⟩
    refine h n _ ?_
    rw [show q.app n (s.fst.app n z) = (s.snd.app n z).1 from app_congr s.condition n z]
    exact (s.snd.app n z).2
  let l : s.pt ⟶ A :=
    SSet.Subcomplex.lift s.fst hs ≫ inv (SSet.Subcomplex.toRange g)
  have hl : l ≫ g = s.fst := by
    rw [← SSet.Subcomplex.toRange_ι g]
    simp only [l, Category.assoc, IsIso.inv_hom_id_assoc]
    exact SSet.Subcomplex.lift_ι _ _
  refine ⟨l, hl, ?_, fun {m} hm _ => ?_⟩
  · change l ≫ p = s.snd
    rw [← cancel_mono L.ι, Category.assoc, ← w, reassoc_of% hl, s.condition]
  · change m ≫ g = s.fst at hm
    exact (cancel_mono g).1 (hm.trans hl.symm)

/-- **A trivial fibration onto the part over a subcomplex extends to a trivial fibration.** -/
theorem exists_trivialFibration_extension {B V W : SSet.{u}} {A : B.Subcomplex} (ε : V ⟶ B)
    (π : W ⟶ (A : SSet.{u})) (e : W ⟶ V) (he : e ≫ ε = π ≫ A.ι)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift e π he)) :
    ∃ (V' : SSet.{u}) (t : V' ⟶ V) (i : W ⟶ V'),
      (MorphismProperty.monomorphisms SSet.{u}).rlp t ∧ i ≫ t = e ∧
        IsPullback i π (t ≫ ε) A.ι := by
  classical
  let κ : Type u := Option (Σ m : SimplexCategory, W.obj (op m))
  let code : W ⟶ cofree κ := cofreeLift fun m w => some ⟨m, w⟩
  have hcode : ∀ n, Function.Injective (code.app n) := fun ⟨m⟩ w w' hw => by
    have := congrFun (congrFun hw m) (𝟙 m)
    rw [cofreeLift_app_id, cofreeLift_app_id] at this
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj this)).2
  let a : W ⟶ V ⊗ cofree κ := lift e code
  have ha : Mono a := by
    have : ∀ n, Mono (a.app n) := fun n => (mono_iff_injective _).2 fun w w' hw =>
      hcode n (congrArg Prod.snd hw :)
    exact NatTrans.mono_of_mono_app _
  let V' : (V ⊗ cofree κ).Subcomplex :=
    { obj := fun n => {z | ∀ (m : SimplexCategoryᵒᵖ) (θ : n ⟶ m),
        ε.app m ((V ⊗ cofree κ).map θ z).1 ∈ A.obj m →
          (V ⊗ cofree κ).map θ z ∈ (SSet.Subcomplex.range a).obj m}
      map := fun {n n'} τ z hz m θ => by
        rw [← Functor.map_comp_apply]
        exact hz m (τ ≫ θ) }
  have haV : SSet.Subcomplex.range a ≤ V' := by
    rintro n _ ⟨w, rfl⟩ m θ -
    exact (SSet.Subcomplex.range a).map θ ⟨w, rfl⟩
  have : Mono (SSet.Subcomplex.lift a haV) := mono_of_mono_fac (SSet.Subcomplex.lift_ι a haV)
  refine ⟨V', V'.ι ≫ fst V (cofree κ), SSet.Subcomplex.lift a haV, ?_, ?_, ?_⟩
  · intro K' K j hj
    refine ⟨fun {top v} sq => ?_⟩
    have : Mono j := hj
    -- the parts over `A`
    let C : K.Subcomplex := A.preimage (v ≫ ε)
    let C' : K'.Subcomplex := C.preimage j
    have hjC' : SSet.Subcomplex.range (C'.ι ≫ j) ≤ C := by
      rintro n _ ⟨x, rfl⟩
      exact x.2
    let jC : (C' : SSet.{u}) ⟶ (C : SSet.{u}) := SSet.Subcomplex.lift _ hjC'
    have hv : top ≫ V'.ι ≫ fst V (cofree κ) = j ≫ v := sq.w
    have hC' : SSet.Subcomplex.range (C'.ι ≫ top ≫ V'.ι) ≤ SSet.Subcomplex.range a := by
      rintro n _ ⟨x, rfl⟩
      have := (top.app n x.1).2 n (𝟙 n)
      rw [Functor.map_id_apply] at this
      refine this ?_
      rw [show (top.app n x.1).1.1 = v.app n (j.app n x.1) from app_congr hv n x.1]
      exact x.2
    let w' : (C' : SSet.{u}) ⟶ W :=
      SSet.Subcomplex.lift _ hC' ≫ inv (SSet.Subcomplex.toRange a)
    have hw' : w' ≫ a = C'.ι ≫ top ≫ V'.ι := by
      rw [← SSet.Subcomplex.toRange_ι a]
      simp only [w', Category.assoc, IsIso.inv_hom_id_assoc]
      exact SSet.Subcomplex.lift_ι _ _
    have hCA : SSet.Subcomplex.range (C.ι ≫ v ≫ ε) ≤ A := by
      rintro n _ ⟨x, rfl⟩
      exact x.2
    let vC : (C : SSet.{u}) ⟶ pullback ε A.ι :=
      pullback.lift (C.ι ≫ v) (SSet.Subcomplex.lift _ hCA)
        (by rw [Category.assoc, SSet.Subcomplex.lift_ι])
    have hjC : jC ≫ C.ι = C'.ι ≫ j := SSet.Subcomplex.lift_ι _ _
    have hwe : w' ≫ e = C'.ι ≫ j ≫ v := by
      have := hw' =≫ fst V (cofree κ)
      simpa [a, hv] using this
    have sqC : CommSq w' jC (pullback.lift e π he) vC := ⟨by
      refine pullback.hom_ext ?_ ((cancel_mono A.ι).1 ?_)
      · refine ((Category.assoc _ _ _).trans (w' ≫= pullback.lift_fst _ _ _)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (jC ≫= pullback.lift_fst _ _ _)).symm
        rw [reassoc_of% hjC, hwe]
      · refine (congrArg (· ≫ A.ι)
          ((Category.assoc _ _ _).trans (w' ≫= pullback.lift_snd _ _ _))).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ A.ι)
          ((Category.assoc _ _ _).trans (jC ≫= pullback.lift_snd _ _ _))).symm
        rw [Category.assoc w', Category.assoc jC, SSet.Subcomplex.lift_ι, ← he, reassoc_of% hwe,
          reassoc_of% hjC]⟩
    have : Mono jC := mono_of_mono_fac hjC
    have := h jC this
    let w := sqC.lift
    have hwv : w ≫ e = C.ι ≫ v := by
      exact (congrArg (w ≫ ·) (pullback.lift_fst e π he)).symm.trans
        ((Category.assoc _ _ _).symm.trans
        ((sqC.fac_right =≫ pullback.fst ε A.ι).trans (pullback.lift_fst _ _ _)))
    -- the new coordinate
    let cf : ∀ m : SimplexCategory, K.obj (op m) → κ := fun m x =>
      if hx : x ∈ C.obj (op m) then code.app (op m) (w.app (op m) ⟨x, hx⟩) m (𝟙 m)
      else if hx' : ∃ y, j.app (op m) y = x then
        ((top ≫ V'.ι ≫ snd V (cofree κ)).app (op m) hx'.choose) m (𝟙 m)
      else none
    let c : K ⟶ cofree κ := cofreeLift cf
    have hc₁ : C.ι ≫ c = w ≫ code := cofree_hom_ext fun m x => by
      refine (cofreeLift_app_id cf m x.1).trans ?_
      exact dif_pos x.2
    have hc₂ : j ≫ c = top ≫ V'.ι ≫ snd V (cofree κ) := cofree_hom_ext fun m y => by
      refine (cofreeLift_app_id cf m (j.app (op m) y)).trans ?_
      by_cases hy : j.app (op m) y ∈ C.obj (op m)
      · refine (dif_pos hy).trans ?_
        have h₁ := app_congr sqC.fac_left (op m) ⟨y, hy⟩
        have h₂ := app_congr (hw' =≫ snd V (cofree κ)) (op m) ⟨y, hy⟩
        refine congrFun (congrFun ((congrArg (code.app (op m)) h₁).trans ?_) m) (𝟙 m)
        exact h₂
      · have hy' : ∃ y', j.app (op m) y' = j.app (op m) y := ⟨y, rfl⟩
        refine (dif_neg hy).trans ((dif_pos hy').trans ?_)
        rw [(mono_iff_injective (j.app (op m))).1 inferInstance hy'.choose_spec]
    have hz : SSet.Subcomplex.range (lift v c) ≤ V' := by
      rintro n _ ⟨x, rfl⟩ m θ hm
      rw [← NatTrans.naturality_apply] at hm ⊢
      refine ⟨w.app m ⟨K.map θ x, hm⟩, ?_⟩
      exact Prod.ext (app_congr hwv m ⟨K.map θ x, hm⟩)
        (app_congr hc₁ m ⟨K.map θ x, hm⟩).symm
    refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift (lift v c) hz, ?_, ?_⟩
    · rw [← cancel_mono V'.ι, Category.assoc, SSet.Subcomplex.lift_ι]
      ext1
      · rw [Category.assoc, Category.assoc, lift_fst]
        exact hv.symm
      · rw [Category.assoc, Category.assoc, lift_snd, hc₂]
    · rw [SSet.Subcomplex.lift_ι_assoc, lift_fst]
  · rw [SSet.Subcomplex.lift_ι_assoc, lift_fst]
  · refine isPullback_of_range_eq _ ?_ fun n z hz => ?_
    · rw [Category.assoc, SSet.Subcomplex.lift_ι_assoc, lift_fst_assoc, he]
    · have := z.2 n (𝟙 n)
      rw [Functor.map_id_apply] at this
      obtain ⟨w, hw⟩ := this hz
      exact ⟨w, Subtype.ext hw⟩

/-- **Fibrations over two subcomplexes covering the base, with a common part over their
intersection, glue to a fibration.** -/
theorem exists_fibration_glue {L R S : P.Subcomplex} (hSL : S ≤ L) (hSR : S ≤ R)
    (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ S) {V V' W : SSet.{u}} (p : V ⟶ (L : SSet.{u}))
    (r : V' ⟶ (R : SSet.{u})) [Fibration p] [Fibration r] {π : W ⟶ (S : SSet.{u})}
    {iL : W ⟶ V} {iR : W ⟶ V'} (sqL : IsPullback π iL (SSet.Subcomplex.homOfLE hSL) p)
    (sqR : IsPullback π iR (SSet.Subcomplex.homOfLE hSR) r) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ P) (gL : V ⟶ Y) (gR : V' ⟶ Y), Fibration q ∧
      IsPullback gL p q L.ι ∧ IsPullback gR r q R.ι ∧ iL ≫ gL = iR ≫ gR := by
  classical
  have hiL : Mono iL := sqL.mono_snd_of_mono
  have hiR : Mono iR := sqR.mono_snd_of_mono
  let κ : Type u := Option ((Σ m : SimplexCategory, V.obj (op m)) ⊕
    (Σ m : SimplexCategory, V'.obj (op m)))
  let uR : V' ⟶ cofree κ := cofreeLift fun m y => some (Sum.inr ⟨m, y⟩)
  let uf : ∀ m : SimplexCategory, V.obj (op m) → κ := fun m y =>
    if hy : ∃ w, iL.app (op m) w = y then (iR ≫ uR).app (op m) hy.choose m (𝟙 m)
    else some (Sum.inl ⟨m, y⟩)
  let uL : V ⟶ cofree κ := cofreeLift uf
  let aR : V' ⟶ P ⊗ cofree κ := lift (r ≫ R.ι) uR
  let aL : V ⟶ P ⊗ cofree κ := lift (p ≫ L.ι) uL
  have hagree : iL ≫ uL = iR ≫ uR := cofree_hom_ext fun m w => by
    refine (cofreeLift_app_id uf m (iL.app (op m) w)).trans ?_
    have hy : ∃ w', iL.app (op m) w' = iL.app (op m) w := ⟨w, rfl⟩
    refine (dif_pos hy).trans ?_
    rw [(mono_iff_injective (iL.app (op m))).1 inferInstance hy.choose_spec]
  have haR : ∀ n, Function.Injective (aR.app n) := by
    rintro ⟨m⟩ y y' h
    have := congrFun (congrFun (congrArg Prod.snd h :) m) (𝟙 m)
    change uR.app (op m) y m (𝟙 m) = uR.app (op m) y' m (𝟙 m) at this
    rw [cofreeLift_app_id, cofreeLift_app_id] at this
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Option.some.inj this))).2
  have hagree' : iL ≫ aL = iR ≫ aR := by
    ext1
    · simp only [aL, aR, Category.assoc, lift_fst]
      rw [← reassoc_of% sqL.w, ← reassoc_of% sqR.w]
      rfl
    · simpa [aL, aR] using hagree
  have haL : ∀ n, Function.Injective (aL.app n) := by
    rintro ⟨m⟩ y y' h
    have hu := congrFun (congrFun (congrArg Prod.snd h :) m) (𝟙 m)
    change uL.app (op m) y m (𝟙 m) = uL.app (op m) y' m (𝟙 m) at hu
    rw [cofreeLift_app_id, cofreeLift_app_id] at hu
    simp only [uf] at hu
    have hR : ∀ w, (iR ≫ uR).app (op m) w m (𝟙 m) = some (Sum.inr ⟨m, iR.app (op m) w⟩) :=
      fun w => cofreeLift_app_id (fun m y => (some (Sum.inr ⟨m, y⟩) : κ)) m (iR.app (op m) w)
    by_cases hy : ∃ w, iL.app (op m) w = y <;> by_cases hy' : ∃ w, iL.app (op m) w = y'
    · rw [dif_pos hy, dif_pos hy', hR, hR] at hu
      rw [← hy.choose_spec, ← hy'.choose_spec, (mono_iff_injective (iR.app (op m))).1
        inferInstance (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Option.some.inj hu))).2)]
    · rw [dif_pos hy, dif_neg hy', hR] at hu
      cases hu
    · rw [dif_neg hy, dif_pos hy', hR] at hu
      cases hu
    · rw [dif_neg hy, dif_neg hy'] at hu
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Option.some.inj hu))).2
  let Y : (P ⊗ cofree κ).Subcomplex := SSet.Subcomplex.range aL ⊔ SSet.Subcomplex.range aR
  let gL : V ⟶ (Y : SSet.{u}) := SSet.Subcomplex.lift aL le_sup_left
  let gR : V' ⟶ (Y : SSet.{u}) := SSet.Subcomplex.lift aR le_sup_right
  let q : (Y : SSet.{u}) ⟶ P := Y.ι ≫ fst P (cofree κ)
  have : Mono gL := by
    have : ∀ n, Mono (gL.app n) := fun n => (mono_iff_injective _).2 fun y y' h =>
      haL n (congrArg Subtype.val h)
    exact NatTrans.mono_of_mono_app _
  have : Mono gR := by
    have : ∀ n, Mono (gR.app n) := fun n => (mono_iff_injective _).2 fun y y' h =>
      haR n (congrArg Subtype.val h)
    exact NatTrans.mono_of_mono_app _
  have hL : IsPullback gL p q L.ι := by
    refine isPullback_of_range_eq _ ?_ ?_
    · simp [gL, q, aL]
    · rintro ⟨m⟩ ⟨z, ⟨y, hy⟩ | ⟨y, hy⟩⟩ hz
      · exact ⟨y, Subtype.ext hy⟩
      · subst hy
        obtain ⟨w, -, hw⟩ := exists_app_of_isPullback sqR
          (⟨(r.app (op m) y).1, hinf _ ⟨hz, (r.app (op m) y).2⟩⟩ : S.obj (op m)) y
          (Subtype.ext rfl)
        refine ⟨iL.app (op m) w, Subtype.ext ?_⟩
        exact (app_congr hagree' (op m) w).trans (congrArg (aR.app (op m)) hw)
  have hR : IsPullback gR r q R.ι := by
    refine isPullback_of_range_eq _ ?_ ?_
    · simp [gR, q, aR]
    · rintro ⟨m⟩ ⟨z, ⟨y, hy⟩ | ⟨y, hy⟩⟩ hz
      · subst hy
        obtain ⟨w, -, hw⟩ := exists_app_of_isPullback sqL
          (⟨(p.app (op m) y).1, hinf _ ⟨(p.app (op m) y).2, hz⟩⟩ : S.obj (op m)) y
          (Subtype.ext rfl)
        refine ⟨iR.app (op m) w, Subtype.ext ?_⟩
        exact (app_congr hagree' (op m) w).symm.trans (congrArg (aL.app (op m)) hw)
      · exact ⟨y, Subtype.ext hy⟩
  refine ⟨Y, q, gL, gR, ?_, hL, hR, ?_⟩
  · rw [SSet.modelCategoryQuillen.fibration_iff]
    intro D D' j hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    refine ⟨fun {top σ} sq => ?_⟩
    have aux : ∀ {A : P.Subcomplex} {X : SSet.{u}} {s : X ⟶ (A : SSet.{u})} {g : X ⟶ _}
        [Fibration s], IsPullback g s q A.ι → SSet.yonedaEquiv σ ∈ A.obj (op ⦋n + 1⦌) →
        sq.HasLift := by
      intro A X s g _ hA hσ
      let σ' : Δ[n + 1] ⟶ (A : SSet.{u}) := SSet.yonedaEquiv.symm ⟨_, hσ⟩
      have hσ' : σ' ≫ A.ι = σ := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp]
        exact congrArg Subtype.val
          ((SSet.yonedaEquiv (X := (A : SSet.{u})) (n := ⦋n + 1⦌)).apply_symm_apply ⟨_, hσ⟩))
      have sqA : CommSq (hA.lift top (Λ[n + 1, i].ι ≫ σ') (by
          rw [Category.assoc, hσ', sq.w])) Λ[n + 1, i].ι s σ' := ⟨hA.lift_snd _ _ _⟩
      exact CommSq.HasLift.mk' ⟨sqA.lift ≫ g,
        by rw [sqA.fac_left_assoc, hA.lift_fst],
        by rw [Category.assoc, hA.w, sqA.fac_right_assoc, hσ']⟩
    rcases hcover.ge (op ⦋n + 1⦌) (Set.mem_univ (SSet.yonedaEquiv σ)) with hσ | hσ
    · exact aux hL hσ
    · exact aux hR hσ
  · rw [← cancel_mono Y.ι, Category.assoc, Category.assoc]
    simpa [gL, gR] using hagree'

end TangleGeneral.Glued
