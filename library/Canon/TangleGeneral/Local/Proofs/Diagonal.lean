import Canon.TangleGeneral.Local.Proofs.Box
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Diagonals of simplicial diagrams

The diagonal of a simplicial diagram is filtered by the simplices coming from the image of a map
or from low degrees, so the diagonal of a map which is a local monomorphism in each degree is
local.  By mapping cylinders the same holds for maps local in each degree, in particular for maps
that are weak equivalences at each index in each degree.  A diagram is the diagonal of its
degrees.

The file adapts `CobordismLow.Structured.Proofs.Local.Diagonal` and
`CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.diagonal`: the diagonal of a simplicial diagram.
* `TangleGeneral.Local.degrees`, `degreesIso`: the degrees of a diagram, with it as diagonal.

## Main results

* `TangleGeneral.Local.isLocal_diagonal_map`: degreewise local monomorphisms.
* `TangleGeneral.Local.isLocal_diagonal_map_of_isLocal`: degreewise local maps.
* `TangleGeneral.Local.isLocal_diagonal_map_of_levelwise`: degreewise levelwise weak equivalences.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

/-- The diagonal of a simplicial simplicial set. -/
def diagonalSet : (SimplexCategoryᵒᵖ ⥤ SSet.{0}) ⥤ SSet.{0} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- The diagonal of a simplicial diagram. -/
def diagonal : (SimplexCategoryᵒᵖ ⥤ Diagram N) ⥤ Diagram N :=
  flipFunctor _ _ _ ⋙
    (Functor.whiskeringRight (Fin N → SimplexCategory)ᵒᵖ _ _).obj diagonalSet

namespace DiagonalFiltration

variable {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z) {d d' : (Fin N → SimplexCategory)ᵒᵖ}
    {l l' : SimplexCategoryᵒᵖ}

variable (Z) in
/-- The action of a map of simplices on the simplices of a simplicial diagram. -/
abbrev act {a b : SimplexCategory} (g : a ⟶ b) (y : ((Z.obj (op b)).obj d).obj l) :
    ((Z.obj (op a)).obj d).obj l :=
  ((Z.map g.op).app d).app l y

variable (Z) in
/-- The action turns composites into composites. -/
theorem act_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (y : ((Z.obj (op c)).obj d).obj l) : act Z (f ≫ g) y = act Z f (act Z g y) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (Z.map_comp g.op f.op) d) l) y

variable (Z) in
/-- The identity acts trivially. -/
theorem act_id {a : SimplexCategory} (y : ((Z.obj (op a)).obj d).obj l) : act Z (𝟙 a) y = y :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (Z.map_id (op a)) d) l) y

variable (Z) in
/-- The action commutes with the faces and degeneracies inside a level. -/
theorem map_act {a b : SimplexCategory} (g : a ⟶ b) (f : l ⟶ l')
    (y : ((Z.obj (op b)).obj d).obj l) :
    ((Z.obj (op a)).obj d).map f (act Z g y) = act Z g (((Z.obj (op b)).obj d).map f y) :=
  (NatTrans.naturality_apply ((Z.map g.op).app d) f y).symm

variable (Z) in
/-- The action commutes with the maps of the diagrams. -/
theorem app_act {a b : SimplexCategory} (g : a ⟶ b) (u : d ⟶ d')
    (y : ((Z.obj (op b)).obj d).obj l) :
    ((Z.obj (op a)).map u).app l (act Z g y) = act Z g (((Z.obj (op b)).map u).app l y) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((Z.map g.op).naturality u) l) y).symm

/-- The simplices in the image of a map of simplicial diagrams, in one degree. -/
abbrev imageSub (a : SimplexCategoryᵒᵖ) : Sub (Z.obj a) := Sub.range (α.app a)

/-- The image is closed under the action. -/
theorem mem_imageSub_act {a b : SimplexCategory} (g : a ⟶ b)
    {y : ((Z.obj (op b)).obj d).obj l} (h : (imageSub α (op b)).Mem y) :
    (imageSub α (op a)).Mem (act Z g y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨act W g w, ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (α.naturality g.op) d) l) w⟩

/-- A simplex is collapsed below `k` when it is acted on by a map that identifies two consecutive
vertices among the first `k + 1`. -/
def Collapsed (n k : ℕ) (y : ((Z.obj (op ⦋n⦌)).obj d).obj l) : Prop :=
  ∃ (i : Fin n) (m : ℕ) (g : ⦋n⦌ ⟶ ⦋m⦌) (x : ((Z.obj (op ⦋m⦌)).obj d).obj l),
    (i : ℕ) < k ∧ g.toOrderHom i.castSucc = g.toOrderHom i.succ ∧ act Z g x = y

/-- The simplices of degree `n` in the image or collapsed below `k`. -/
def part (n k : ℕ) : Sub (Z.obj (op ⦋n⦌)) :=
  Sub.ofMem (fun y ↦ (imageSub α (op ⦋n⦌)).Mem y ∨ Collapsed n k y)
    (fun f _ h ↦ h.imp ((imageSub α _).mem_map f) fun ⟨i, m, g, x, hi, hg, hx⟩ ↦
      ⟨i, m, g, ((Z.obj (op ⦋m⦌)).obj _).map f x, hi, hg, by rw [← hx, map_act]⟩)
    fun u _ _ h ↦ h.imp ((imageSub α _).mem_app u) fun ⟨i, m, g, x, hi, hg, hx⟩ ↦
      ⟨i, m, g, ((Z.obj (op ⦋m⦌)).map u).app _ x, hi, hg, by rw [← hx, app_act]⟩

/-- Nothing is collapsed below zero. -/
theorem part_zero (n : ℕ) : part α n 0 = imageSub α (op ⦋n⦌) :=
  Sub.ext fun _ ↦ ⟨fun h ↦ h.resolve_right fun ⟨_, _, _, _, hi, _⟩ ↦ Nat.not_lt_zero _ hi, Or.inl⟩

/-- The simplices collapsed below `k` are collapsed below a larger bound. -/
theorem part_mono {n k k' : ℕ} (h : k ≤ k') : part α n k ≤ part α n k' :=
  fun _ _ _ hy ↦ hy.imp id fun ⟨i, m, g, x, hi, hg, hx⟩ ↦
    ⟨i, m, g, x, hi.trans_le h, hg, hx⟩

/-- In the simplices degenerate along the degeneracy `k`, the part collapsed below `k` is that of
one degree less. -/
theorem preimage_part {n k : ℕ} (hk : k ≤ n) :
    Sub.preimage (Z.map (SimplexCategory.σ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))).op)
        (part α (n + 1) k) = part α n k := by
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let s : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ i
  let δ : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ i.succ
  have hret : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y : ((Z.obj (op ⦋n⦌)).obj d).obj l), act Z δ (act Z s y) = y := fun y ↦ by
    rw [← act_comp, show δ ≫ s = 𝟙 _ from SimplexCategory.δ_comp_σ_succ, act_id]
  ext d l y
  constructor
  · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
    · refine Or.inl ?_
      rw [← hret y]
      exact mem_imageSub_act α δ hy
    · refine Or.inr ⟨⟨j, by omega⟩, m, δ ≫ g, x, hj, ?_, ?_⟩
      · change g.toOrderHom (i.succ.succAbove _) = g.toOrderHom (i.succ.succAbove _)
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega),
          Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i]; omega)]
        convert hg using 2 <;> exact congrArg _ (Fin.ext rfl)
      · rw [act_comp, hx]
        exact hret y
  · rintro (hy | ⟨j, m, g, x, hj, hg, hx⟩)
    · exact Or.inl (mem_imageSub_act α s hy)
    · refine Or.inr ⟨j.castSucc, m, s ≫ g, x, hj, ?_, ?_⟩
      · change g.toOrderHom (i.predAbove _) = g.toOrderHom (i.predAbove _)
        rw [Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega),
          Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i]; omega)]
        convert hg using 2 <;> exact Fin.ext rfl
      · rw [act_comp, hx]

/-- The inclusions of the image and of the collapsed simplices are local. -/
theorem isLocal_part [∀ a, Mono (α.app a)] (h : ∀ a, IsLocal (α.app a)) :
    ∀ n k, k ≤ n → IsLocal (part α n k).ι := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [part_zero]
    exact Sub.isLocal_ι_range _ (h _)
  | succ n ih =>
    intro k
    induction k with
    | zero =>
      intro _
      rw [part_zero]
      exact Sub.isLocal_ι_range _ (h _)
    | succ k ihk =>
      intro hk
      let i : Fin (n + 1) := ⟨k, hk⟩
      let s : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ i
      let δ : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ i.succ
      have hδs : δ ≫ s = 𝟙 _ := SimplexCategory.δ_comp_σ_succ
      have hret : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
          (y : ((Z.obj (op ⦋n⦌)).obj d).obj l),
          act Z δ (act Z s y) = y := fun y ↦ by rw [← act_comp, hδs, act_id]
      have hpre := preimage_part α (k := k) (Nat.lt_succ_iff.1 hk)
      have hmem : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
          (y : ((Z.obj (op ⦋n⦌)).obj d).obj l),
          (part α (n + 1) (k + 1)).Mem (act Z s y) := fun y ↦
        Or.inr ⟨i, n, s, y, Nat.lt_succ_self k,
          (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm, rfl⟩
      have hcover : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
          (z : ((Z.obj (op ⦋n + 1⦌)).obj d).obj l), (part α (n + 1) (k + 1)).Mem z →
            (part α (n + 1) k).Mem z ∨ ∃ y, act Z s y = z := by
        rintro d l z (hz | ⟨j, m, g, x, hj, hg, hx⟩)
        · exact Or.inl (Or.inl hz)
        · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | hj'
          · exact Or.inl (Or.inr ⟨j, m, g, x, hj', hg, hx⟩)
          · obtain rfl : j = i := Fin.ext hj'
            obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g i hg
            exact Or.inr ⟨act Z g' x, by rw [← act_comp]; exact hx⟩
      have hinj : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
          (y y' : ((Z.obj (op ⦋n⦌)).obj d).obj l), ¬ (part α (n + 1) k).Mem (act Z s y) →
            ¬ (part α (n + 1) k).Mem (act Z s y') → act Z s y = act Z s y' → y = y' :=
        fun y y' _ _ e ↦ by rw [← hret y, e, hret]
      exact (Sub.isLocal_of_attach (Z.map s.op) (part_mono α k.le_succ) hmem hcover hinj
        (hpre.symm ▸ ih k (Nat.lt_succ_iff.1 hk))).of_comp_left
          (by rw [Sub.homOfLE_ι]; exact ihk (Nat.le_of_succ_le hk))

/-- A simplex acted on from a smaller degree is collapsed. -/
theorem collapsed_of_lt {n m : ℕ} (hm : m < n) (g : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((Z.obj (op ⦋m⦌)).obj d).obj l) : Collapsed n n (act Z g x) := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hg : ¬ Function.Injective g.toOrderHom := fun hi ↦ by
    have := Fintype.card_le_of_injective _ hi
    simp at this
    omega
  obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective g hg
  exact ⟨i, m, SimplexCategory.σ i ≫ θ, x, i.2,
    congrArg θ.toOrderHom
      ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm), rfl⟩

/-- A collapsed simplex is acted on from the degree below. -/
theorem exists_act_of_collapsed {n k : ℕ} {y : ((Z.obj (op ⦋n⦌)).obj d).obj l}
    (h : Collapsed n k y) :
    ∃ (m : ℕ) (_ : m < n) (g : ⦋n⦌ ⟶ ⦋m⦌) (x : ((Z.obj (op ⦋m⦌)).obj d).obj l),
      act Z g x = y := by
  obtain ⟨i, m, g, x, -, hg, rfl⟩ := h
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨g', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g i hg
  exact ⟨n, n.lt_succ_self, SimplexCategory.σ i, act Z g' x, (act_comp Z _ _ x).symm⟩

/-- The part of the diagonal from the image or from degrees below `n`. -/
def skel (n : ℕ) : Sub (diagonal.obj Z) :=
  Sub.ofMem (fun {_d l} z ↦ (imageSub α l).Mem z ∨
      ∃ (m : ℕ) (_ : m < n) (θ : l.unop ⟶ ⦋m⦌) (y : ((Z.obj (op ⦋m⦌)).obj _d).obj l),
        act Z θ y = z)
    (fun {d l l'} f z h ↦ by
      change (imageSub α l').Mem (((Z.obj l').obj d).map f (act Z f.unop z)) ∨ _
      refine h.imp (fun hz ↦ (imageSub α l').mem_map f (mem_imageSub_act α f.unop hz)) ?_
      rintro ⟨m, hm, θ, y, rfl⟩
      refine ⟨m, hm, f.unop ≫ θ, ((Z.obj (op ⦋m⦌)).obj d).map f y, ?_⟩
      rw [← map_act, act_comp]
      rfl)
    fun {d d'} u {l} z h ↦ by
      change (imageSub α l).Mem (((Z.obj l).map u).app l z) ∨ _
      refine h.imp ((imageSub α l).mem_app u) ?_
      rintro ⟨m, hm, θ, y, rfl⟩
      exact ⟨m, hm, θ, ((Z.obj (op ⦋m⦌)).map u).app l y, (app_act Z θ u y).symm⟩

/-- The filtration increases. -/
theorem skel_le_succ (n : ℕ) : skel α n ≤ skel α (n + 1) :=
  fun _ _ _ hz ↦ hz.imp id fun ⟨m, hm, h⟩ ↦ ⟨m, hm.trans n.lt_succ_self, h⟩

/-- The filtration begins with the image of the diagonal. -/
theorem skel_zero : skel α 0 = Sub.range (diagonal.map α) :=
  Sub.ext fun _ ↦ ⟨fun h ↦ h.resolve_right fun ⟨_, hm, _⟩ ↦ Nat.not_lt_zero _ hm, Or.inl⟩

/-- The filtration exhausts the diagonal. -/
theorem iUnion_skel : Sub.iUnion (skel α) = Sub.full (diagonal.obj Z) :=
  Sub.ext fun {_d l} z ↦ ⟨fun _ ↦ trivial, fun _ ↦
    ⟨l.unop.len + 1, Or.inr ⟨l.unop.len, Nat.lt_succ_self _, 𝟙 _, z, act_id Z _⟩⟩⟩

variable (Z) in
/-- The simplices of one degree, times the simplex, mapped to the diagonal. -/
def cellMap (n : ℕ) : Z.obj (op ⦋n⦌) ⋙ tensorRight Δ[n] ⟶ diagonal.obj Z where
  app d :=
    { app := fun _ ↦ ↾fun z ↦ act Z (SSet.stdSimplex.objEquiv z.2) z.1
      naturality := fun l l' f ↦ by
        ext z
        refine Eq.trans ?_ (congrArg (((Z.obj l').obj d).map f)
          (act_comp Z f.unop (SSet.stdSimplex.objEquiv z.2) z.1))
        exact (map_act Z _ f z.1).symm }
  naturality d d' u := by
    ext l z
    exact (app_act Z (SSet.stdSimplex.objEquiv z.2) u z.1).symm

/-- A surjective monotone map of finite ordinals has a monotone section through each point. -/
theorem exists_section {a n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} (hθ : Function.Surjective θ.toOrderHom)
    (p : Fin (a + 1)) :
    ∃ s : ⦋n⦌ ⟶ ⦋a⦌, s ≫ θ = 𝟙 _ ∧ s.toOrderHom (θ.toOrderHom p) = p := by
  classical
  choose c hc using hθ
  let f : Fin (n + 1) → Fin (a + 1) := fun i ↦ if i = θ.toOrderHom p then p else c i
  have hf : ∀ i, θ.toOrderHom (f i) = i := fun i ↦ by
    by_cases h : i = θ.toOrderHom p
    · simp [f, h]
    · simp [f, h, hc]
  refine ⟨SimplexCategory.Hom.mk ⟨f, fun i j hij ↦ ?_⟩, ?_, if_pos rfl⟩
  · rcases le_total (f i) (f j) with h | h
    · exact h
    · have := θ.toOrderHom.monotone h
      rw [hf, hf] at this
      rw [le_antisymm hij this]
  · ext i : 3
    exact hf i

/-- Two presentations by uncollapsed simplices outside the image are equal. -/
theorem eq_of_act_eq {a : SimplexCategory} {n : ℕ} {θ θ' : a ⟶ ⦋n⦌}
    (hθ : Function.Surjective θ.toOrderHom) {y y' : ((Z.obj (op ⦋n⦌)).obj d).obj l}
    (hy : ¬ (part α n n).Mem y) (e : act Z θ y = act Z θ' y') : y = y' ∧ θ = θ' := by
  obtain ⟨a, rfl⟩ : ∃ j, a = ⦋j⦌ := ⟨a.len, rfl⟩
  have key : ∀ s : ⦋n⦌ ⟶ ⦋a⦌, s ≫ θ = 𝟙 _ → s ≫ θ' = 𝟙 _ ∧ y = y' := fun s hs ↦ by
    have hy' : act Z (s ≫ θ') y' = y := by rw [act_comp, ← e, ← act_comp, hs, act_id]
    have hinj : Function.Injective (s ≫ θ').toOrderHom := by
      by_contra hni
      cases n with
      | zero => exact hni (Function.injective_of_subsingleton (α := Fin 1) _)
      | succ n =>
        obtain ⟨i, g, hg⟩ := SimplexCategory.eq_σ_comp_of_not_injective (s ≫ θ') hni
        refine hy (Or.inr ⟨i, n + 1, s ≫ θ', y', i.2, ?_, hy'⟩)
        rw [hg]
        exact congrArg g.toOrderHom
          ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm)
    have : Mono (s ≫ θ') := SimplexCategory.mono_iff_injective.2 hinj
    have hid := SimplexCategory.eq_id_of_mono (s ≫ θ')
    exact ⟨hid, by rw [← hy', hid, act_id]⟩
  refine ⟨(key _ (exists_section hθ 0).choose_spec.1).2, ?_⟩
  ext p : 3
  obtain ⟨s, hs, hsp⟩ := exists_section hθ p
  have hp : (s ≫ θ').toOrderHom (θ.toOrderHom p) = θ'.toOrderHom p :=
    congrArg θ'.toOrderHom hsp
  rw [(key s hs).1] at hp
  exact hp

/-- A point of a cell is in the previous stage exactly when its first factor is in the image or
collapsed or its second is on the boundary. -/
theorem preimage_cellMap (n : ℕ) :
    Sub.preimage (cellMap Z n) (skel α n) = (part α n n).boxSub (SSet.boundary n) := by
  ext d l ⟨y, s⟩
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.{0}.symm.surjective s
  obtain ⟨a, rfl⟩ : ∃ j, l = op ⦋j⦌ := ⟨l.unop.len, rfl⟩
  constructor
  · intro hz
    by_cases hθ : Function.Surjective θ.toOrderHom
    · refine Or.inl ?_
      obtain ⟨c, hc, -⟩ := exists_section hθ 0
      have hret : act Z c (act Z θ y) = y := by rw [← act_comp, hc, act_id]
      have hz' : (skel α n).Mem (K := d) (l := op ⦋a⦌) (act Z θ y) :=
        SSet.stdSimplex.objEquiv.{0}.apply_symm_apply θ ▸
          (show (skel α n).Mem (K := d) (l := op ⦋a⦌)
            (act Z (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.symm θ)) y) from hz)
      rcases hz' with h | ⟨m, hm, θ', y', h⟩
      · exact Or.inl (hret ▸ mem_imageSub_act α c h)
      · refine Or.inr ?_
        change Collapsed n n y
        rw [← hret, show act Z c (act Z θ y) = act Z (c ≫ θ') y' by rw [act_comp, h]; rfl]
        exact collapsed_of_lt hm _ _
    · exact Or.inr hθ
  · intro h
    suffices hs : (skel α n).Mem (K := d) (l := op ⦋a⦌) (act Z θ y) by
      change (skel α n).Mem (K := d) (l := op ⦋a⦌)
        (act Z (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.symm θ)) y)
      rwa [SSet.stdSimplex.objEquiv.{0}.apply_symm_apply θ]
    rcases h with (h | h) | h
    · exact Or.inl (mem_imageSub_act α θ h)
    · obtain ⟨m, hm, g, x, rfl⟩ := exists_act_of_collapsed h
      exact Or.inr ⟨m, hm, θ ≫ g, x, act_comp Z θ g x⟩
    · cases n with
      | zero => exact (h fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      | succ n =>
        obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ h
        exact Or.inr ⟨n, n.lt_succ_self, θ', act Z (SimplexCategory.δ i) y,
          (act_comp Z _ _ y).symm⟩

/-- Each step of the filtration is local. -/
theorem isLocal_skel_succ [∀ a, Mono (α.app a)] (h : ∀ a, IsLocal (α.app a)) (n : ℕ) :
    IsLocal (Sub.homOfLE (skel_le_succ α n)) := by
  refine Sub.isLocal_of_attach (cellMap Z n) (skel_le_succ α n)
    (fun {d l} z ↦ Or.inr ⟨n, n.lt_succ_self, _, z.1, rfl⟩) ?_ ?_ ?_
  · rintro d l z (hz | ⟨m, hm, θ, y, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hm' | rfl
      · exact Or.inl (Or.inr ⟨m, hm', θ, y, rfl⟩)
      · exact Or.inr ⟨(y, SSet.stdSimplex.objEquiv.{0}.symm θ),
          congrArg (act Z · y) (SSet.stdSimplex.objEquiv.{0}.apply_symm_apply θ)⟩
  · intro d l z z' hz hz' e
    have hmem : ¬ ((part α n n).boxSub (SSet.boundary n)).Mem z := by
      rw [← preimage_cellMap]
      exact hz
    obtain ⟨hy, hs⟩ := not_or.1 hmem
    obtain ⟨h₁, h₂⟩ := eq_of_act_eq α (of_not_not hs) hy e
    exact Prod.ext h₁ (SSet.stdSimplex.objEquiv.injective h₂)
  · rw [preimage_cellMap]
    exact Sub.isLocal_boxSub _ _ (isLocal_part α h n n le_rfl)

end DiagonalFiltration

open DiagonalFiltration

/-- The diagonal of a degreewise monomorphism of simplicial diagrams is a monomorphism. -/
theorem mono_diagonal_map {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    [∀ a, Mono (α.app a)] : Mono (diagonal.map α) :=
  have := fun d ↦
    have := fun l ↦ (mono_iff_injective (((diagonal.map α).app d).app l)).2
      (injective_app_of_mono (α.app l) d l)
    NatTrans.mono_of_mono_app ((diagonal.map α).app d)
  NatTrans.mono_of_mono_app (diagonal.map α)

/-- The diagonal of a map of simplicial diagrams that is a local monomorphism in each degree is
local. -/
theorem isLocal_diagonal_map {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    [∀ a, Mono (α.app a)] (h : ∀ a, IsLocal (α.app a)) : IsLocal (diagonal.map α) := by
  have : Mono (diagonal.map α) := mono_diagonal_map α
  have hzero : IsLocal (skel α 0).ι := by
    refine Sub.isLocal_ι_of_le (show skel α 0 ≤ Sub.iUnion (skel α) from fun _ _ _ hz ↦ ⟨0, hz⟩)
      (Sub.isLocal_of_chain _ (skel_le_succ α) (isLocal_skel_succ α h)) ?_
    rw [iUnion_skel]
    exact have := Sub.isIso_ι_full (diagonal.obj Z); isLocal_of_isIso _
  rw [skel_zero] at hzero
  have : IsIso (Sub.lift (diagonal.map α) (Sub.range _) fun y ↦ ⟨y, rfl⟩) :=
    Sub.isIso_lift_range _
  rw [← Sub.lift_ι (diagonal.map α) (Sub.range _) fun y ↦ ⟨y, rfl⟩]
  exact (isLocal_of_isIso _).comp hzero


namespace DiagonalCylinder

/-- The start of the cylinder of a diagram. -/
noncomputable def start (X : (Diagram N)) : X ⟶ X ⋙ tensorRight Δ[1] where
  app _ := SSet.ι₀
  naturality _ _ _ := rfl

/-- The end of the cylinder of a diagram. -/
noncomputable def finish (X : (Diagram N)) : X ⟶ X ⋙ tensorRight Δ[1] where
  app _ := SSet.ι₁
  naturality _ _ _ := rfl

/-- The projection of the cylinder of a diagram. -/
noncomputable def cylinderFst (X : (Diagram N)) : X ⋙ tensorRight Δ[1] ⟶ X where
  app d := CartesianMonoidalCategory.fst (X.obj d) Δ[1]
  naturality _ _ _ := rfl

instance (X : (Diagram N)) : Mono (start X) :=
  mono_of_mono_fac (show start X ≫ cylinderFst X = 𝟙 X from rfl)

/-- The start of the cylinder is local. -/
theorem isLocal_start (X : (Diagram N)) : IsLocal (start X) :=
  isLocal_of_levelwise fun d ↦
    (Canon.isWeakEquivalence_ι (X.obj d)).1

variable {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)

variable (W) in
/-- The cylinders of the degrees of a simplicial diagram. -/
noncomputable abbrev cylinder : SimplexCategoryᵒᵖ ⥤ (Diagram N) :=
  W ⋙ (Functor.whiskeringRight (Fin N → SimplexCategory)ᵒᵖ SSet.{0} SSet.{0}).obj
    (tensorRight Δ[1])

variable (W) in
/-- The start of the cylinders of a simplicial diagram. -/
noncomputable def startMap : W ⟶ cylinder W where
  app a := start (W.obj a)
  naturality _ _ _ := rfl

variable (W) in
/-- The end of the cylinders of a simplicial diagram. -/
noncomputable def finishMap : W ⟶ cylinder W where
  app a := finish (W.obj a)
  naturality _ _ _ := rfl

variable (W) in
/-- The projection of the cylinders. -/
noncomputable def project : cylinder W ⟶ W where
  app a := cylinderFst (W.obj a)
  naturality _ _ _ := rfl

/-- The mapping cylinder of a map of simplicial diagrams. -/
noncomputable abbrev mapCylinder : SimplexCategoryᵒᵖ ⥤ (Diagram N) :=
  pushout (startMap W) α

/-- The square of a mapping cylinder in one degree. -/
theorem isPushout_app (a : SimplexCategoryᵒᵖ) :
    IsPushout (start (W.obj a)) (α.app a) ((pushout.inl (startMap W) α).app a)
      ((pushout.inr (startMap W) α).app a) :=
  (IsPushout.of_hasPushout (startMap W) α).map ((evaluation _ (Diagram N)).obj a)

/-- The start of the source in the mapping cylinder. -/
noncomputable def source : W ⟶ mapCylinder α :=
  finishMap W ≫ pushout.inl _ _

/-- The retraction of the mapping cylinder. -/
noncomputable def retract : mapCylinder α ⟶ Z :=
  pushout.desc (project W ≫ α) (𝟙 Z) (by ext a d l x; rfl)

/-- The source followed by the retraction is the map. -/
theorem source_retract : source α ≫ retract α = α := by
  rw [source, Category.assoc, retract, pushout.inl_desc]
  rfl

instance (a : SimplexCategoryᵒᵖ) : Mono ((pushout.inr (startMap W) α).app a) :=
  mono_of_mono_fac (show (pushout.inr (startMap W) α).app a ≫ (retract α).app a = 𝟙 (Z.obj a) by
    rw [← NatTrans.comp_app, retract, pushout.inr_desc]; rfl)

/-- The source is a monomorphism in each degree. -/
instance mono_source (a : SimplexCategoryᵒᵖ) : Mono ((source α).app a) := by
  have : ∀ d, Mono (((source α).app a).app d) := fun d ↦ by
    have : ∀ l, Mono ((((source α).app a).app d).app l) := fun l ↦ by
      have hp := ((isPushout_app α a).map ((evaluation _ SSet.{0}).obj d)).map
        ((evaluation _ (Type 0)).obj l)
      let f : ((W.obj a ⋙ tensorRight Δ[1]).obj d).obj l ⟶ Option (((W.obj a).obj d).obj l) :=
        ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 1 then some z.1 else none
      let g : ((Z.obj a).obj d).obj l ⟶ Option (((W.obj a).obj d).obj l) := ↾fun _ ↦ none
      obtain ⟨r, hr, -⟩ := hp.exists_desc f g (by
        refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
        exact if_neg (t := some w) (show ¬ ((0 : Fin 2) = 1) by decide))
      refine (mono_iff_injective _).2 fun x y e ↦ Option.some_injective _ ?_
      have key : ∀ w, r ((((source α).app a).app d).app l w) = some w := fun w ↦
        (ConcreteCategory.congr_hom hr _).trans (if_pos (e := none) (show (1 : Fin 2) = 1 from rfl))
      exact (key x).symm.trans ((congrArg (fun z ↦ r z) e).trans (key y))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

end DiagonalCylinder

open DiagonalCylinder

/-- The diagonal of a map of simplicial diagrams that is local in each degree is local. -/
theorem isLocal_diagonal_map_of_isLocal {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    (h : ∀ a, IsLocal (α.app a)) : IsLocal (diagonal.map α) := by
  have hinr : ∀ a, IsLocal ((pushout.inr (startMap W) α).app a) := fun a ↦
    (isLocal_start (W.obj a)).of_isPushout (isPushout_app α a).flip
  have hretr : ∀ a, IsLocal ((retract α).app a) := fun a ↦ (hinr a).of_comp_left (by
    rw [← NatTrans.comp_app, retract, pushout.inr_desc]
    exact isLocal_of_isIso _)
  have hsource : ∀ a, IsLocal ((source α).app a) := fun a ↦ (hretr a).of_comp_right (by
    rw [← NatTrans.comp_app, source_retract]
    exact h a)
  have hdiag : IsLocal (diagonal.map (retract α)) :=
    (isLocal_diagonal_map (pushout.inr (startMap W) α) hinr).of_comp_left (by
      rw [← Functor.map_comp, retract, pushout.inr_desc]
      exact isLocal_of_isIso _)
  rw [← source_retract α, Functor.map_comp]
  exact (isLocal_diagonal_map _ hsource).comp hdiag

/-- The diagonal of a map of simplicial diagrams that is a levelwise weak equivalence in each
degree is local. -/
theorem isLocal_diagonal_map_of_levelwise {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    (h : ∀ a d, Canon.IsWeakEquivalence ((α.app a).app d)) : IsLocal (diagonal.map α) :=
  isLocal_diagonal_map_of_isLocal α fun a ↦ isLocal_of_levelwise (h a)


/-- The simplicial diagram of the degrees of a diagram. -/
def degrees (X : Diagram N) : SimplexCategoryᵒᵖ ⥤ Diagram N where
  obj := degree X
  map f := Functor.whiskerLeft X
    (Functor.whiskerRight ((evaluation _ _).map f) (Functor.const SimplexCategoryᵒᵖ))
  map_id a := by
    ext d l x
    exact (X.obj d).map_id_apply a x
  map_comp f g := by
    ext d l x
    exact (X.obj d).map_comp_apply f g x

/-- A diagram is the diagonal of its degrees. -/
def degreesIso (X : Diagram N) : diagonal.obj (degrees X) ≅ X :=
  NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext x; rfl)
    fun _ ↦ by ext l x; rfl

end TangleGeneral.Local
