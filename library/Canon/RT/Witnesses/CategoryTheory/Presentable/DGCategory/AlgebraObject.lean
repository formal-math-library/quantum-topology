import Canon.CategoryTheory.Presentable.DGCategory.AlgebraObject
import Canon.CategoryTheory.Presentable.DGCategory.AlgebraObject.Sanity
import Mathlib.CategoryTheory.Elements
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.AlgebraObject

namespace NerveTools

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

/-- `f : x ⟶ y` is coCartesian for `P` in the strong (1-categorical) sense. -/
def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The simplex of `Λ[n+2, 0]` given by `g`, which misses a vertex `j ≠ 0`. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of `σ` on a horn simplex `t`. -/
def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa [Fin.ext_iff] using congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

/-- A vertex `j ≠ 0` of `Λ[n+2, 0]` different from `a` and `b`, when `a ≠ 1`. -/
def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

/-- The vertex `a` of the horn. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

/-- The object of `σ` at the vertex `a`. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` of `σ` on the edge `a → b`. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-coCartesian morphism gives a `N(P)`-coCartesian edge of the nerve. -/
theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift

section NerveExt
variable {D : Type} [Category.{0} D]

/-- Maps `Δ[m] ⟶ N(D)` agreeing on a subcomplex containing the spine are equal. -/
theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

end NerveExt

section Inner

theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl

theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp [h]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    simp at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega

/-- The nerve of any functor is an inner fibration. -/
theorem innerFibration_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (F : D ⥤ E) :
    InnerFibration (nerveMap F) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
  rw [← Category.assoc, ← hσ', sq.w]

end Inner

end NerveTools

section Model

open NerveTools SSet.nerveSimplexCategoryOp

/-- The base `Δᵒᵖ`, lifted to `AsSmall`. -/
abbrev Base : Type := AsSmall.{0} SimplexCategoryᵒᵖ

/-- The object `[n]` of the base. -/
abbrev cN (n : ℕ) : Base := AsSmall.up.obj (op ⦋n⦌)

variable (M : Type) [Monoid M]

/-- The bar construction `N(BM) : Δᵒᵖ ⥤ Type` of the monoid `M`, on the base. -/
def barF : Base ⥤ Type := AsSmall.down ⋙ (nerve (SingleObj M) : SimplexCategoryᵒᵖ ⥤ Type)

/-- The category of elements of `N(BM)`: `C^⊗`, before taking nerves. -/
abbrev El : Type := (barF M).Elements

/-- The projection `C^⊗ = N(∫ N(BM)) ⟶ N(Δᵒᵖ)`. -/
abbrev proj : nerve (El M) ⟶ nerveSimplexCategoryOp.{0} :=
  nerveMap (CategoryOfElements.π (barF M))

/-- The fiber of the projection over `[n]`. -/
abbrev Fib (n : ℕ) : SSet.{0} := fiber (proj M) (vertex n)

variable {M}

/-- Every morphism of the category of elements is strongly coCartesian. -/
theorem isStrongCocart_el {x y : El M} (f : x ⟶ y) :
    IsStrongCocart (CategoryOfElements.π (barF M)) f := by
  intro z g β hβ
  refine ⟨⟨β, ?_⟩, ⟨?_, rfl⟩, ?_⟩
  · have hg := g.2
    have hβ' : f.1 ≫ β = g.1 := hβ
    rw [← hβ'] at hg
    have h2 : (barF M).map (f.1 ≫ β) x.2 = (barF M).map β ((barF M).map f.1 x.2) :=
      Functor.map_comp_apply (barF M) f.1 β x.2
    exact (congrArg (fun a => (barF M).map β a) f.2).symm.trans (h2.symm.trans hg)
  · exact CategoryOfElements.ext _ _ _ hβ
  · rintro h ⟨-, hh⟩
    exact CategoryOfElements.ext _ _ _ hh

variable (M) in
/-- Every edge of `C^⊗` is coCartesian (a left fibration). -/
theorem isCocartesianEdge_proj (e : (nerve (El M)) _⦋1⦌) : IsCocartesianEdge (proj M) e := by
  obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective (e : ComposableArrows (El M) 1)
  exact isCocartesianEdge_nerveMap _ f (isStrongCocart_el f)

/-- The element of `N(BM)` at `c` carried by an object over `c`. -/
def val {c : Base} (d : El M) (h : d.1 = c) : (barF M).obj c := (barF M).map (eqToHom h) d.2

theorem eq_mk_val {c : Base} (d : El M) (h : d.1 = c) : d = ⟨c, val d h⟩ := by
  obtain ⟨d₁, d₂⟩ := d
  change d₁ = c at h
  subst h
  simp only [val, eqToHom_refl, Functor.map_id_apply]
  rfl

theorem eqToHom_val {X Y : El M} (h : X = Y) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem el_eq_of {X Y : El M} (f : X ⟶ Y) (h : X.1 = Y.1) (hf : f.1 = eqToHom h) : X = Y := by
  obtain ⟨X₁, X₂⟩ := X
  obtain ⟨Y₁, Y₂⟩ := Y
  obtain ⟨f₁, hf₁⟩ := f
  change X₁ = Y₁ at h
  subst h
  change f₁ = 𝟙 _ at hf
  subst hf
  change (barF M).map (𝟙 _) X₂ = Y₂ at hf₁
  rw [Functor.map_id_apply] at hf₁
  rw [hf₁]

/-- The constant `k`-chain at an object. -/
abbrev cst (k : ℕ) (d : El M) : ComposableArrows (El M) k := (Functor.const _).obj d

/-- A chain lying over a constant chain is constant. -/
theorem chain_eq_cst {k : ℕ} {c : Base} (σ : ComposableArrows (El M) k)
    (hσ : σ ⋙ CategoryOfElements.π (barF M) = (Functor.const _).obj c) :
    σ = cst k ⟨c, val (σ.obj 0) (Functor.congr_obj hσ 0)⟩ := by
  have hobj : ∀ j, σ.obj j = σ.obj 0 := fun j => by
    have := Functor.congr_hom hσ (homOfLE (Fin.zero_le j))
    simp only [Functor.comp_map, CategoryOfElements.π_map] at this
    erw [Category.id_comp, eqToHom_trans] at this
    exact (el_eq_of _ _ this).symm
  fapply CategoryTheory.Functor.ext
  · intro j
    exact (hobj j).trans (eq_mk_val _ _)
  · intro j j' f
    apply CategoryOfElements.ext
    have := Functor.congr_hom hσ f
    simp only [Functor.comp_map, CategoryOfElements.π_map] at this
    erw [Category.id_comp, eqToHom_trans] at this
    rw [this, CategoryOfElements.comp_val, CategoryOfElements.comp_val, eqToHom_val,
      eqToHom_val]
    rw [show ((cst k ⟨c, val (σ.obj 0) (Functor.congr_obj hσ 0)⟩).map f).val = 𝟙 c from rfl]
    erw [Category.id_comp, eqToHom_trans]
    rfl

variable (M) in
/-- The chain in `C^⊗` of a simplex of the fiber over `[n]`. -/
def chain {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m) :
    ComposableArrows (El M) m.unop.len :=
  (pullback.fst (proj M) (const (X := Δ[0]) (vertex n))).app _ x

theorem chain_comp_π {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m) :
    chain M x ⋙ CategoryOfElements.π (barF M) = (Functor.const _).obj (cN n) :=
  congrArg (fun f => f.app _ x) (pullback.condition (f := proj M) (g := const (vertex n)))

/-- The element of `N(BM)_n` carried by a simplex of the fiber over `[n]`. -/
def aOf {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m) : (barF M).obj (cN n) :=
  val ((chain M x).obj 0) (Functor.congr_obj (chain_comp_π x) 0)

theorem chain_eq {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m) :
    chain M x = cst _ ⟨cN n, aOf x⟩ :=
  chain_eq_cst _ (chain_comp_π x)

theorem aOf_unique {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m)
    (a : (barF M).obj (cN n)) (h : chain M x = cst _ ⟨cN n, a⟩) : aOf x = a := by
  have := (chain_eq x).symm.trans h
  have h0 := Functor.congr_obj this 0
  exact eq_of_heq (Sigma.mk.inj h0).2

theorem aOf_map {n : ℕ} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : (Fib M n).obj m) :
    aOf ((Fib M n).map g x) = aOf x := by
  refine aOf_unique _ _ ?_
  have : chain M ((Fib M n).map g x) = (nerve (El M)).map g (chain M x) :=
    NatTrans.naturality_apply (pullback.fst (proj M) (const (X := Δ[0]) (vertex n))) g x
  rw [this, chain_eq]
  rfl

/-- The object `⟨c, a⟩` of the category of elements. -/
abbrev mkEl (c : Base) (a : (barF M).obj c) : El M := ⟨c, a⟩

/-- The lift of `f.op : [n] ⟶ [m]` of `Δᵒᵖ` starting at `⟨[n], a⟩`. -/
def liftHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : (barF M).obj (cN n)) :
    mkEl (cN n) a ⟶ mkEl (cN m) ((barF M).map (AsSmall.up.map f.op) a) :=
  ⟨AsSmall.up.map f.op, rfl⟩

theorem mk₁_liftHom_comp_π {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : (barF M).obj (cN n)) :
    ComposableArrows.mk₁ (liftHom f a) ⋙ CategoryOfElements.π (barF M) =
      ComposableArrows.mk₁ (AsSmall.up.map f.op) :=
  ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- The chain of the transport at a simplex `(x, t)`. -/
def transportApp {n : ℕ} (i : Fin n) {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m)
    (t : Δ[1].obj m) : ComposableArrows (El M) m.unop.len :=
  (stdSimplex.monotone_apply (t : Δ[1] _⦋m.unop.len⦌)).functor ⋙
    ComposableArrows.mk₁ (liftHom (SimplexCategory.mkOfSucc i) (aOf x))

variable (M) in
/-- The coCartesian transport of the fiber over `[n]` along `ρⁱ : [n] ⟶ [1]`. -/
def transport {n : ℕ} (i : Fin n) : Fib M n ⊗ Δ[1] ⟶ nerve (El M) where
  app m := ↾fun p => transportApp i p.1 p.2
  naturality m m' g := by
    ext p
    change transportApp i ((Fib M n).map g p.1) (Δ[1].map g p.2) = _
    unfold transportApp
    rw [aOf_map]
    rfl

theorem transport_over {n : ℕ} (i : Fin n) :
    transport M i ≫ proj M =
      snd _ _ ≫ SSet.yonedaEquiv.symm (edge (SimplexCategory.mkOfSucc i)) := by
  ext m p
  change transportApp i p.1 p.2 ⋙ CategoryOfElements.π (barF M) = _
  unfold transportApp
  rw [Functor.assoc, mk₁_liftHom_comp_π]
  rfl

theorem transport_const {n : ℕ} (i : Fin n) (e : Fin 2) {m : SimplexCategoryᵒᵖ}
    (x : (Fib M n).obj m) :
    transportApp i x ((const (X := Fib M n) (stdSimplex.obj₀Equiv.symm e)).app m x) =
      cst _ ((ComposableArrows.mk₁ (liftHom (SimplexCategory.mkOfSucc i) (aOf x))).obj e) := by
  fapply CategoryTheory.Functor.ext
  · intro j; rfl
  · intro j j' f
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (ComposableArrows.mk₁ _).map_id _

variable (M) in
/-- The Segal functor `C^⊗_[n] ⟶ C^⊗_[1]`, `i`-th component. -/
def segalProj {n : ℕ} (i : Fin n) : Fib M n ⟶ Fib M 1 :=
  pullback.lift (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport M i)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, transport_over, lift_snd_assoc, const_comp, comp_const]
      congr 1)

theorem aOf_segalProj {n : ℕ} (i : Fin n) {m : SimplexCategoryᵒᵖ} (x : (Fib M n).obj m) :
    aOf ((segalProj M i).app m x) =
      (barF M).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op) (aOf x) := by
  refine aOf_unique _ _ ?_
  have h : chain M ((segalProj M i).app m x) =
      ((lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport M i).app m x) :=
    congrArg (fun (f : Fib M n ⟶ nerve (El M)) => f.app m x) (pullback.lift_fst _ _ _)
  rw [h]
  exact transport_const i 1 x

variable (M) in
/-- The Segal transports of `C^⊗`. -/
def segalTransport (n : ℕ) : SegalTransport (proj M) n where
  proj := segalProj M
  transport := transport M
  transport_over := transport_over
  transport_zero i := by
    ext m x
    refine (transport_const i 0 x).trans ?_
    exact (chain_eq x).symm
  transport_one i := by rw [segalProj, pullback.lift_fst]
  transport_cocartesian i c := isCocartesianEdge_proj M _

variable (M) in
/-- The unique vertex of `N(BM)`. -/
def v₀ : (nerve (SingleObj M)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star M)

theorem vtx_eq (v : (nerve (SingleObj M)) _⦋0⦌) : v = v₀ M := ComposableArrows.ext₀ rfl

/-- The path of `N(BM)` with edges `a`. -/
def pathOf {n : ℕ} (a : Fin n → (barF M).obj (cN 1)) : (nerve (SingleObj M)).Path n where
  vertex _ := v₀ M
  arrow := a
  arrow_src _ := vtx_eq _
  arrow_tgt _ := vtx_eq _

/-- Gluing `n` edges of `N(BM)` to an `n`-simplex (the inverse of the Segal map). -/
def glue {n : ℕ} (a : Fin n → (barF M).obj (cN 1)) : (barF M).obj (cN n) :=
  (Nerve.strictSegal (SingleObj M)).spineToSimplex (pathOf a)

theorem glue_arrow {n : ℕ} (a : Fin n → (barF M).obj (cN 1)) (i : Fin n) :
    (barF M).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op) (glue a) = a i :=
  (Nerve.strictSegal (SingleObj M)).spineToSimplex_arrow i (pathOf a)

theorem glue_spine {n : ℕ} (b : (barF M).obj (cN n)) :
    glue (fun i => (barF M).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op) b) = b := by
  have h : pathOf (fun i => (barF M).map (AsSmall.up.map (SimplexCategory.mkOfSucc i).op) b) =
      (nerve (SingleObj M)).spine n b :=
    SSet.Path.ext (funext fun _ => (vtx_eq _).symm) rfl
  unfold glue
  rw [h]
  exact (Nerve.strictSegal (SingleObj M)).spineToSimplex_spine_apply b

variable (M) in
/-- The inverse of the Segal map, as a map to `C^⊗`. -/
def segalInvFst (n : ℕ) : (∏ᶜ fun _ : Fin n => Fib M 1) ⟶ nerve (El M) where
  app m := ↾fun y => cst _ (mkEl (cN n)
    (glue fun i => aOf ((Pi.π (fun _ : Fin n => Fib M 1) i).app m y)))
  naturality m m' g := by
    ext y
    have h : ∀ i, (Pi.π (fun _ : Fin n => Fib M 1) i).app m'
        ((∏ᶜ fun _ : Fin n => Fib M 1).map g y) =
          (Fib M 1).map g ((Pi.π (fun _ : Fin n => Fib M 1) i).app m y) := fun i =>
      NatTrans.naturality_apply (Pi.π (fun _ : Fin n => Fib M 1) i) g y
    change cst _ (mkEl (cN n) (glue fun i => aOf ((Pi.π (fun _ : Fin n => Fib M 1) i).app m'
      ((∏ᶜ fun _ : Fin n => Fib M 1).map g y)))) = _
    simp only [h, aOf_map]
    rfl

variable (M) in
/-- The inverse of the Segal map `C^⊗_[n] ⟶ (C^⊗_[1])ⁿ`. -/
def segalInv (n : ℕ) : (∏ᶜ fun _ : Fin n => Fib M 1) ⟶ Fib M n :=
  pullback.lift (segalInvFst M n) (stdSimplex.isTerminalObj₀.from _) (by ext m y; rfl)

theorem segalInv_fst (n : ℕ) : segalInv M n ≫ pullback.fst _ _ = segalInvFst M n :=
  pullback.lift_fst _ _ _

theorem aOf_segalInv (n : ℕ) {m : SimplexCategoryᵒᵖ} (y : (∏ᶜ fun _ : Fin n => Fib M 1).obj m) :
    aOf ((segalInv M n).app m y) =
      glue fun i => aOf ((Pi.π (fun _ : Fin n => Fib M 1) i).app m y) :=
  aOf_unique _ _ (congrArg (fun (f : (∏ᶜ fun _ : Fin n => Fib M 1) ⟶ nerve (El M)) => f.app m y)
    (segalInv_fst n))

theorem isIso_segal (n : ℕ) : IsIso (Pi.lift (segalProj M (n := n))) := by
  refine ⟨⟨segalInv M n, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, segalInv_fst, Category.id_comp]
      ext m x
      have hπ : ∀ i, (Pi.π (fun _ : Fin n => Fib M 1) i).app m
          ((Pi.lift (segalProj M (n := n))).app m x) = (segalProj M i).app m x := fun i => by
        have := congrArg (fun (f : Fib M n ⟶ Fib M 1) => f.app m x)
          (Pi.lift_π (segalProj M (n := n)) i)
        exact this
      change cst _ (mkEl (cN n) (glue fun i => aOf ((Pi.π (fun _ : Fin n => Fib M 1) i).app m
        ((Pi.lift (segalProj M (n := n))).app m x)))) = chain M x
      simp only [hπ, aOf_segalProj, glue_spine]
      exact (chain_eq x).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    apply pullback.hom_ext
    · ext m y
      change chain M ((segalProj M i).app m ((segalInv M n).app m y)) =
        chain M ((Pi.π (fun _ : Fin n => Fib M 1) i).app m y)
      rw [chain_eq, chain_eq, aOf_segalProj, aOf_segalInv, glue_arrow]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable (M) in
/-- `C^⊗ ⟶ N(Δᵒᵖ)` is a monoidal ∞-category. -/
theorem isMonoidalFibration_proj : IsMonoidalFibration (proj M) where
  innerFibration := innerFibration_nerveMap _
  exists_cocartesian {m n} f x := by
    refine ⟨ComposableArrows.mk₁ (liftHom f (aOf x)), ?_, ?_, isCocartesianEdge_proj M _⟩
    · change _ = chain M x
      rw [chain_eq x]
      exact ComposableArrows.ext₀ rfl
    · exact mk₁_liftHom_comp_π f (aOf x)
  segal n := ⟨segalTransport M n, by
    haveI : IsIso (Pi.lift (segalTransport M n).proj) := isIso_segal (M := M) n
    exact isCategoricalEquivalence_of_isIso_dgAlg _⟩

variable (M) in
/-- The monoidal ∞-category of the discrete monoid `M`. -/
def discreteMonoidal : MonoidalInfinityCategory.{0} :=
  ⟨nerve (El M), proj M, isMonoidalFibration_proj M⟩

variable (M) in
/-- The unit of `M` in every `N(BM)_n`: the constant chain at the one object. -/
def unitElt (c : Base) : (barF M).obj c := (Functor.const _).obj (SingleObj.star M)

variable (M) in
/-- The section `Δᵒᵖ ⥤ ∫ N(BM)` of the unit. -/
def unitSection : Base ⥤ El M where
  obj c := mkEl c (unitElt M c)
  map f := ⟨f, rfl⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

variable (M) in
/-- The unit algebra of the monoidal ∞-category of `M`. -/
def unitAlgebra : (discreteMonoidal M).AlgebraObject where
  sec := nerveMap (unitSection M)
  sec_proj := by ext m x; rfl
  map_convex _ _ := isCocartesianEdge_proj M _

end Model

/-- **Model** (`SegalTransport`): the Segal functors `C^⊗_[2] ⟶ C^⊗_[1]` of the monoidal
∞-category of the discrete monoid `(ℕ, +)`, with their coCartesian transports along `ρ⁰, ρ¹`.
Catalogue: rt-def-monoidal-∞-category. -/
def segalTransportNat : SegalTransport (proj (Multiplicative ℕ)) 2 :=
  segalTransport (Multiplicative ℕ) 2

/-- **Model** (`IsMonoidalFibration`): `N(∫ N(Bℕ)) ⟶ N(Δᵒᵖ)`, the bar construction of the
discrete monoid `(ℕ, +)` as a coCartesian fibration satisfying the Segal condition.
Catalogue: rt-def-monoidal-∞-category. -/
theorem isMonoidalFibration_nat : IsMonoidalFibration (proj (Multiplicative ℕ)) :=
  isMonoidalFibration_proj _

/-- **Model** (`MonoidalInfinityCategory`): the discrete monoid `(ℕ, +)` as a monoidal
∞-category; its underlying ∞-category is the discrete simplicial set `ℕ`.
Catalogue: rt-def-monoidal-∞-category. -/
def natMonoidal : MonoidalInfinityCategory.{0} := discreteMonoidal (Multiplicative ℕ)

/-- **Model** (`AlgebraObject`): the unit algebra of the monoidal ∞-category `(ℕ, +)`, the
section of `N(∫ N(Bℕ)) ⟶ N(Δᵒᵖ)` at the constant chains `(0, …, 0)`. In a discrete monoidal
∞-category the unit algebra is the only algebra object.
Catalogue: rt-def-algebra-object. -/
def natUnitAlgebra : natMonoidal.AlgebraObject := unitAlgebra (Multiplicative ℕ)

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.AlgebraObject

