import Canon.AlgebraicTopology.Quasicategory.Operad.TensK

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.TensK

universe u

/-- `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)`: the simplices all of whose arrows are injective maps of `Δ`. -/
def semiSub : (deltaOpNerve.{u}).Subcomplex where
  obj _ := {σ | ∀ (i j) (g : i ⟶ j), Mono (σ.down.map g).unop}
  map _ _ hσ := fun _ _ _ => hσ _ _ _

/-- Arrows of `Δᵒᵖ` equal as arrows are injective together. -/
lemma mono_unop_iff_of_arrow_eq {a b c d : SimplexCategoryᵒᵖ} {f : a ⟶ b} {g : c ⟶ d}
    (h : Arrow.mk f = Arrow.mk g) : Mono f.unop ↔ Mono g.unop := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff f g).1 h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

/-- The composable arrows of `Δᵒᵖ` named by `τ : Δ[n] → N(Δᵒᵖ)`. -/
def arrowsOf {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) : ComposableArrows SimplexCategoryᵒᵖ n :=
  (SSet.yonedaEquiv τ).down

/-- The arrow of the edge `a → b` of a simplex `τ : Δ[n] → N(Δᵒᵖ)`. -/
lemma edge_hom (n : ℕ) (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a b : Fin (n + 1)) (h : a ≤ b) :
    Arrow.mk (τ.app _ (stdSimplex.edge n a b h)).down.hom =
      Arrow.mk ((arrowsOf τ).map (homOfLE h)) := by
  rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

lemma mem_one_iff (s : deltaOpNerve.{u} _⦋1⦌) :
    s ∈ semiSub.obj _ ↔ Mono s.down.hom.unop := by
  obtain ⟨F⟩ := s
  refine ⟨fun h => h 0 1 _, fun h i j g => ?_⟩
  have hg := leOfHom g
  fin_cases i <;> fin_cases j
  · rw [Subsingleton.elim g (𝟙 _), F.map_id]; exact inferInstanceAs (Mono (𝟙 _))
  · rw [Subsingleton.elim g (homOfLE (by decide))]; exact h
  · exact absurd hg (by decide)
  · rw [Subsingleton.elim g (𝟙 _), F.map_id]; exact inferInstanceAs (Mono (𝟙 _))

lemma mem_iff (n : ℕ) (τ : Δ[n] ⟶ deltaOpNerve.{u}) :
    SSet.yonedaEquiv τ ∈ semiSub.obj _ ↔
      ∀ a b (h : a ≤ b), τ.app _ (stdSimplex.edge n a b h) ∈ semiSub.obj _ := by
  simp only [mem_one_iff, mono_unop_iff_of_arrow_eq (edge_hom _ _ _ _ _)]
  refine ⟨fun H a b h => H a b _, fun H a b g => ?_⟩
  rw [Subsingleton.elim g (homOfLE (leOfHom g))]
  exact H a b _

/-- The lift of `τ` through `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)`. -/
def liftOf {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (h : SSet.yonedaEquiv τ ∈ semiSub.obj _) :
    Δ[n] ⟶ semiSub.{u} :=
  SSet.yonedaEquiv.symm (⟨SSet.yonedaEquiv τ, h⟩ : (semiSub.{u} : SSet.{u}) _⦋n⦌)

lemma liftOf_ι {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (h : SSet.yonedaEquiv τ ∈ semiSub.obj _) :
    liftOf τ h ≫ semiSub.ι = τ :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, liftOf]; erw [Equiv.apply_symm_apply]; rfl)

/-- A lifting problem against `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)` is solved when the bottom simplex lies
in `N(Δ_sᵒᵖ)`. -/
lemma hasLift_of_mem {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex} {σ : (A : SSet.{u}) ⟶ semiSub}
    {τ : Δ[n] ⟶ deltaOpNerve.{u}} (sq : CommSq σ A.ι semiSub.ι τ)
    (h : SSet.yonedaEquiv τ ∈ semiSub.obj _) : sq.HasLift :=
  ⟨⟨{ l := liftOf τ h
      fac_left := (cancel_mono semiSub.ι).1 (by rw [Category.assoc, liftOf_ι, sq.w])
      fac_right := liftOf_ι τ h }⟩⟩

/-- An edge of a horn over `τ` gives an edge of `τ` in `N(Δ_sᵒᵖ)`. -/
lemma mem_of_horn {n : ℕ} {i : Fin (n + 1)} {σ : (Λ[n, i] : SSet.{u}) ⟶ semiSub}
    {τ : Δ[n] ⟶ deltaOpNerve.{u}} (sq : CommSq σ Λ[n, i].ι semiSub.ι τ) (a b : Fin (n + 1))
    (h : a ≤ b) (H : Finset.card {i, a, b} ≤ n) :
    τ.app _ (stdSimplex.edge n a b h) ∈ semiSub.obj _ := by
  have := congrArg (fun f => f.app _ (horn.edge n i a b h H)) sq.w
  simp only [NatTrans.comp_app_apply] at this
  exact this ▸ (σ.app _ _).2

/-- The arrow `a → b` of `τ : Δ[n] → N(Δᵒᵖ)` is injective. -/
def EdgeMono {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a b : Fin (n + 1)) (h : a ≤ b) : Prop :=
  Mono ((arrowsOf τ).map (homOfLE h)).unop

lemma edge_mem_iff {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a b : Fin (n + 1)) (h : a ≤ b) :
    τ.app _ (stdSimplex.edge n a b h) ∈ semiSub.obj _ ↔ EdgeMono τ a b h := by
  rw [mem_one_iff, mono_unop_iff_of_arrow_eq (edge_hom _ _ _ _ _)]; rfl

lemma edgeMono_refl {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a : Fin (n + 1)) :
    EdgeMono τ a a le_rfl := by
  unfold EdgeMono
  rw [show (homOfLE (le_refl a)) = 𝟙 a from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  exact inferInstanceAs (Mono (𝟙 _))

lemma edgeMono_comp {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a b c : Fin (n + 1)) (hab : a ≤ b)
    (hbc : b ≤ c) : EdgeMono τ a c (hab.trans hbc) ↔
      Mono (((arrowsOf τ).map (homOfLE hbc)).unop ≫ ((arrowsOf τ).map (homOfLE hab)).unop) := by
  unfold EdgeMono
  rw [← unop_comp, ← CategoryTheory.Functor.map_comp]
  rfl

lemma mem_of_edgeMono {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u})
    (H : ∀ a b (h : a < b), EdgeMono τ a b h.le) : SSet.yonedaEquiv τ ∈ semiSub.obj _ := by
  rw [mem_iff]
  intro a b h
  rw [edge_mem_iff]
  rcases h.lt_or_eq with h' | rfl
  · exact H a b h'
  · exact edgeMono_refl τ a

lemma edgeMono_of_horn {n : ℕ} {i : Fin (n + 1)} {σ : (Λ[n, i] : SSet.{u}) ⟶ semiSub}
    {τ : Δ[n] ⟶ deltaOpNerve.{u}} (sq : CommSq σ Λ[n, i].ι semiSub.ι τ) (a b : Fin (n + 1))
    (h : a ≤ b) (H : Finset.card {i, a, b} ≤ n) : EdgeMono τ a b h :=
  (edge_mem_iff τ a b h).1 (mem_of_horn sq a b h H)

lemma mem_of_horn_three {n : ℕ} {i : Fin (n + 1)} {σ : (Λ[n, i] : SSet.{u}) ⟶ semiSub}
    {τ : Δ[n] ⟶ deltaOpNerve.{u}} (sq : CommSq σ Λ[n, i].ι semiSub.ι τ) (hn : 3 ≤ n) :
    SSet.yonedaEquiv τ ∈ semiSub.obj _ :=
  mem_of_edgeMono τ fun a b h =>
    edgeMono_of_horn sq a b h.le (Finset.card_le_three.trans hn)

/-- `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)` is an inner fibration. -/
lemma innerFibrations_semiSub : innerFibrations (semiSub.{u}).ι := by
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {σ τ} sq => hasLift_of_mem sq ?_⟩
  rcases n with _ | n
  · obtain rfl : i = 1 := by revert h0 hn; fin_cases i <;> decide
    refine mem_of_edgeMono τ fun a b h => ?_
    have e01 := edgeMono_of_horn sq 0 1 (by decide) (by decide)
    have e12 := edgeMono_of_horn sq 1 2 (by decide) (by decide)
    have e02 : EdgeMono τ 0 2 (by decide) :=
      (edgeMono_comp τ 0 1 2 (by decide) (by decide)).2 (@mono_comp _ _ _ _ _ _ e12 _ e01)
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd h (by decide)
      | exact e01
      | exact e12
      | exact e02
  · exact mem_of_horn_three sq (by omega)

/-- Every edge of `N(Δ_sᵒᵖ)` is coCartesian over `N(Δᵒᵖ)`. -/
lemma isCocartesianEdge_semiSub (e : (semiSub.{u} : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge semiSub.ι e := by
  intro n σ τ _ sq
  refine hasLift_of_mem sq ?_
  rcases n with _ | n
  · refine mem_of_edgeMono τ fun a b h => ?_
    have e01 := edgeMono_of_horn sq 0 1 (by decide) (by decide)
    have e02 := edgeMono_of_horn sq 0 2 (by decide) (by decide)
    have e12 : EdgeMono τ 1 2 (by decide) :=
      @mono_of_mono _ _ _ _ _ _ _ ((edgeMono_comp τ 0 1 2 (by decide) (by decide)).1 e02)
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd h (by decide)
      | exact e01
      | exact e02
      | exact e12
  · exact mem_of_horn_three sq (by omega)

lemma edgeMono_of_sub {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex} {σ : (A : SSet.{u}) ⟶ semiSub}
    {τ : Δ[n] ⟶ deltaOpNerve.{u}} (w : A.ι ≫ τ = σ ≫ semiSub.ι) (a b : Fin (n + 1))
    (h : a ≤ b) (hA : stdSimplex.edge n a b h ∈ A.obj _) : EdgeMono τ a b h := by
  rw [← edge_mem_iff]
  have := congrArg (fun f => f.app _ (⟨_, hA⟩ : (A : SSet.{u}) _⦋1⦌)) w
  exact this ▸ (σ.app _ _).2

lemma edge_mem_boundary (n : ℕ) (a b : Fin (n + 3)) (h : a ≤ b) :
    stdSimplex.edge (n + 2) a b h ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_boundary_iff_notMem_range]
  obtain ⟨j, hja, hjb⟩ : ∃ j : Fin (n + 3), j ≠ a ∧ j ≠ b := by
    by_contra! H
    have h0 := H 0
    have h1 := H 1
    have h2 := H 2
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    omega
  refine ⟨j, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hja (hi.symm.trans rfl)
  · exact hjb (hi.symm.trans rfl)

lemma vertex_one_mem_boundary :
    stdSimplex.obj₀Equiv.symm 1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨0, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  exact absurd hi (by decide)

lemma delta_edge :
    (stdSimplex.δ (Fin.last 2)).app _ (stdSimplex.edge 1 0 1 (by decide)) =
      (stdSimplex.edge 2 0 1 (by decide) : (Δ[2] : SSet.{u}) _⦋1⦌) := by
  decide

/-- Arrows of `Δᵒᵖ` equal as arrows have the same values. -/
lemma val_apply_of_arrow_eq {a b c d : SimplexCategoryᵒᵖ} {f : a ⟶ b} {g : c ⟶ d}
    (h : Arrow.mk f = Arrow.mk g) (x : Fin (b.unop.len + 1)) (y : Fin (d.unop.len + 1))
    (hxy : x.val = y.val) : (f.unop.toOrderHom x).val = (g.unop.toOrderHom y).val := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff f g).1 h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h, Fin.ext hxy]

lemma vertex_obj {n : ℕ} (τ : Δ[n] ⟶ deltaOpNerve.{u}) (a : Fin (n + 1)) :
    (τ.app _ (stdSimplex.obj₀Equiv.symm a)).down.obj 0 = (arrowsOf τ).obj a := by
  rw [← SSet.yonedaEquiv.symm_apply_apply τ]
  rfl

/-- The Segal condition at `k = 0`: `φ : [m] → [w]` is injective once every
`ρⁱ ≫ φ` is. -/
lemma edgeMono_zero_of_segal (n : ℕ) (τ₀ : Δ[1] ⟶ deltaOpNerve.{u})
    (hobj : ((arrowsOf τ₀).obj 1).unop.len = n)
    (H : ∀ i : Fin n, ∃ G : ComposableArrows SimplexCategoryᵒᵖ 2,
      Mono (G.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))).unop ∧
      Arrow.mk (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) =
        Arrow.mk (SimplexCategory.subinterval (n := n) i 1 (by omega)).op ∧
      Arrow.mk (G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) =
        Arrow.mk ((arrowsOf τ₀).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) :
    EdgeMono τ₀ 0 1 (by decide) := by
  unfold EdgeMono
  rw [SimplexCategory.mono_iff_injective]
  apply StrictMono.injective
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  refine lt_of_le_of_ne (OrderHom.monotone _ (Fin.castSucc_lt_succ (i := j)).le) fun heq => ?_
  obtain ⟨G, hG02, hG12, hG01⟩ := H ⟨j, by omega⟩
  have hcomp : (G.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))).unop =
      (G.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).unop ≫
        (G.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))).unop := by
    rw [← unop_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  rw [hcomp, SimplexCategory.mono_iff_injective] at hG02
  have hlen : (G.obj 2).unop.len = 1 := congrArg (fun a => a.right.unop.len) hG12
  have h01 := @hG02 ⟨0, by omega⟩ ⟨1, by omega⟩
  refine absurd (congrArg Fin.val (h01 ?_)) (by simp)
  apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  have v0 := (val_apply_of_arrow_eq hG12 ⟨0, by omega⟩ 0 rfl).trans
    (show _ = 0 + (j : ℕ) from rfl)
  have v1 := (val_apply_of_arrow_eq hG12 ⟨1, by omega⟩ 1 rfl).trans
    (show _ = 1 + (j : ℕ) from rfl)
  rw [val_apply_of_arrow_eq hG01 _ j.castSucc (by rw [v0]; simp only [Fin.val_castSucc]; omega),
    val_apply_of_arrow_eq hG01 _ j.succ (by rw [v1]; simp only [Fin.val_succ]; omega)]
  exact congrArg Fin.val heq

/-- The cones `x → xᵢ` of `N(Δ_sᵒᵖ)` over the `ρⁱ` are relative limits over `N(Δᵒᵖ)`. -/
lemma isDiscreteRelativeLimit_semiSub (n : ℕ) (x : (semiSub.{u} : SSet.{u}) _⦋0⦌)
    (e : Fin n → (semiSub.{u} : SSet.{u}) _⦋1⦌) (hx : semiSub.ι.app _ x = deltaOpVertex n)
    (he : ∀ i, semiSub.ι.app _ (e i) = deltaOpRho n i) :
    IsDiscreteRelativeLimit semiSub.ι x e := by
  intro k ω₀ σ τ₀ τ hω hσ _ hτ₀ hτ hδ
  have sq : ∀ i, CommSq (σ i) Λ[k + 2, Fin.last (k + 2)].ι semiSub.ι (τ i) :=
    fun i => ⟨(hτ i).symm⟩
  obtain ⟨h₀, hi⟩ : SSet.yonedaEquiv τ₀ ∈ semiSub.obj _ ∧
      ∀ i, SSet.yonedaEquiv (τ i) ∈ semiSub.obj _ := by
    rcases k with _ | k
    · have h2 : ∀ i, (τ i).app _ (stdSimplex.edge 2 0 1 (by decide)) =
          τ₀.app _ (stdSimplex.edge 1 0 1 (by decide)) := fun i => by
        rw [← hδ i, NatTrans.comp_app_apply, delta_edge]
      have h1 : ∀ i, (τ i).app _ (stdSimplex.edge 2 1 2 (by decide)) = deltaOpRho n i :=
        fun i => by
          have := congrArg (fun f => f.app _ (horn.edge 2 (Fin.last 2) 1 2 (by decide)
            (by decide))) (hτ i)
          simp only [NatTrans.comp_app_apply] at this
          refine this.trans ?_
          rw [← he i, ← hσ i]
          rfl
      have hv : τ₀.app _ (stdSimplex.obj₀Equiv.symm 1) = deltaOpVertex n := by
        have := congrArg (fun f => f.app _ (⟨_, vertex_one_mem_boundary⟩ :
          (∂Δ[1] : SSet.{u}) _⦋0⦌)) hτ₀
        refine this.trans ?_
        exact (congrArg (fun y => semiSub.ι.app _ y)
          (hω ⟨_, vertex_one_mem_boundary⟩ rfl)).trans hx
      have hobj : ((arrowsOf τ₀).obj 1).unop.len = n := by
        rw [← vertex_obj, hv]
        rfl
      have e₀ : EdgeMono τ₀ 0 1 (by decide) := by
        refine edgeMono_zero_of_segal n τ₀ hobj fun i => ⟨arrowsOf (τ i),
          edgeMono_of_horn (sq i) 0 2 (by decide) (by decide), ?_, ?_⟩
        · rw [← edge_hom, h1]
          rfl
        · rw [← edge_hom, ← edge_hom, h2]
      have h₀ : SSet.yonedaEquiv τ₀ ∈ semiSub.obj _ := by
        refine mem_of_edgeMono τ₀ fun a b h => ?_
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
          revert h; fin_cases a <;> fin_cases b <;> decide
        exact e₀
      refine ⟨h₀, fun i => mem_of_edgeMono _ fun a b h => ?_⟩
      have e01 : EdgeMono (τ i) 0 1 (by decide) := by
        rw [← edge_mem_iff, h2, edge_mem_iff]
        exact e₀
      have e02 := edgeMono_of_horn (sq i) 0 2 (by decide) (by decide)
      have e12 := edgeMono_of_horn (sq i) 1 2 (by decide) (by decide)
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd h (by decide)
        | exact e01
        | exact e02
        | exact e12
    · exact ⟨mem_of_edgeMono τ₀ fun a b h =>
        edgeMono_of_sub hτ₀ a b h.le (edge_mem_boundary k a b h.le),
        fun i => mem_of_horn_three (sq i) (by omega)⟩
  refine ⟨liftOf τ₀ h₀, (cancel_mono semiSub.ι).1 ?_, liftOf_ι _ _, fun i =>
    ⟨liftOf (τ i) (hi i), (cancel_mono semiSub.ι).1 ?_, liftOf_ι _ _, (cancel_mono semiSub.ι).1 ?_⟩⟩
  · rw [Category.assoc, liftOf_ι, hτ₀]
  · rw [Category.assoc, liftOf_ι, hτ i]
  · simp only [Category.assoc, liftOf_ι, hδ i]

lemma mem_zero (s : deltaOpNerve.{u} _⦋0⦌) : s ∈ semiSub.obj _ := by
  obtain ⟨F⟩ := s
  intro i j g
  fin_cases i; fin_cases j
  rw [Subsingleton.elim g (𝟙 _), F.map_id]
  exact inferInstanceAs (Mono (𝟙 _))

lemma mono_subinterval {n : ℕ} (j l : ℕ) (h : j + l ≤ n) :
    Mono (SimplexCategory.subinterval (n := n) j l h) := by
  rw [SimplexCategory.mono_iff_injective]
  intro a b hab
  have : a.val + j = b.val + j := congrArg Fin.val hab
  exact Fin.ext (by omega)

lemma mono_of_isInert {a b : SimplexCategory} {f : a ⟶ b} (hf : SimplexCategory.IsInert f) :
    Mono f := by
  obtain ⟨j, h, rfl⟩ := hf
  exact mono_subinterval _ _ _

/-- `q : N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)` is a planar ∞-operad. -/
theorem isPlanarInfinityOperad_semiSub : IsPlanarInfinityOperad (semiSub.{u}).ι := by
  refine ⟨innerFibrations_semiSub, ?_, ?_, ?_⟩
  · intro x g hg hx
    exact ⟨⟨g, (mem_one_iff g).2 (mono_of_isInert hg)⟩, Subtype.ext hx, rfl,
      isCocartesianEdge_semiSub _⟩
  · intro n x e hx he
    exact isDiscreteRelativeLimit_semiSub n x e hx fun i => (he i).2.1
  · intro n c hc
    refine ⟨⟨deltaOpVertex n, mem_zero _⟩, fun i => ⟨deltaOpRho n i,
      (mem_one_iff _).2 (mono_subinterval (n := n) i 1 (by omega))⟩, rfl, fun i =>
        ⟨?_, ?_, rfl, isCocartesianEdge_semiSub _⟩⟩
    · apply Subtype.ext
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    · apply Subtype.ext
      refine Eq.trans ?_ (hc i).symm
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl

/-- The degeneracy `[1] → [0]` of `Δ`, an edge `[0] → [1]` of `N(Δᵒᵖ)` outside `N(Δ_sᵒᵖ)`. -/
lemma degeneracy_not_mem :
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ (n := 0) 0).op) : deltaOpNerve.{u} _⦋1⦌) ∉
      semiSub.obj _ := by
  intro h
  have h' : Mono (SimplexCategory.σ (n := 0) 0) := (mem_one_iff _).1 h
  have := (SimplexCategory.mono_iff_injective.1 h') (a₁ := 0) (a₂ := 1)
    (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd this (by decide)

/-- `N(Δ_sᵒᵖ)` is a proper simplicial subset of `N(Δᵒᵖ)`: the operad is not the terminal one. -/
theorem semiSub_ne_top : semiSub.{u} ≠ ⊤ := fun h =>
  degeneracy_not_mem.{u} (h ▸ Set.mem_univ _)

/-- The non-unital associative planar ∞-operad `N(Δ_sᵒᵖ) ⊆ N(Δᵒᵖ)`, `Δ_s ⊆ Δ` the injective
maps: its algebras in a monoidal ∞-category are the non-unital associative algebras. It is not
the terminal planar ∞-operad `N(Δᵒᵖ)` (`semiSub_ne_top`). -/
def nonUnitalAssocPlanarOperad : PlanarInfinityOperad.{u} :=
  ⟨semiSub, semiSub.ι, isPlanarInfinityOperad_semiSub⟩

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.TensK

