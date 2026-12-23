import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The nerve of a groupoid is a Kan complex

In a horn with at least three vertices every edge at the distinguished vertex is present. In a
groupoid these edges determine an arrow between any two vertices, hence a simplex, and this simplex
restricts to the given faces.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

namespace GroupoidNerve

variable {C : Type w} [Category.{w} C] {n : ℕ} {i : Fin (n + 3)}
  (φ : (Λ[n + 2, i] : SSet.{w}) ⟶ nerve C)

/-- An operator lands in the horn when it misses a vertex other than the distinguished one. -/
abbrev Misses (i : Fin (n + 3)) {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) : Prop :=
  ∃ d, d ≠ i ∧ ∀ a, g.toOrderHom a ≠ d

omit φ in
theorem Misses.mem {l : ℕ} {g : ⦋l⦌ ⟶ ⦋n + 2⦌} (h : Misses i g) :
    SSet.stdSimplex.objEquiv.symm g ∈ (Λ[n + 2, i] : SSet.Subcomplex (Δ[n + 2] : SSet.{w})).obj
      (op ⦋l⦌) := by
  obtain ⟨d, hd, hg⟩ := h
  rw [SSet.mem_horn_iff_notMem_range]
  exact ⟨d, hd, fun ⟨a, ha⟩ ↦ hg a ha⟩

omit φ in
theorem misses_const (j : Fin (n + 3)) : Misses i (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j) := by
  obtain ⟨d, hd, hd'⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  exact ⟨d, hd, fun _ h ↦ hd' h.symm⟩

/-- The value of the map on a simplex of the horn. -/
def value {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g) : ComposableArrows C l :=
  φ.app (op ⦋l⦌) ⟨SSet.stdSimplex.objEquiv.symm g, hg.mem⟩

theorem value_comp {l l' : ℕ} (h : ⦋l'⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g)
    (g' : ⦋l'⦌ ⟶ ⦋n + 2⦌) (hg' : Misses i g') (e : g' = h ≫ g) :
    value φ g' hg' = (nerve C).map h.op (value φ g hg) := by
  subst e
  exact NatTrans.naturality_apply φ h.op ⟨SSet.stdSimplex.objEquiv.symm g, hg.mem⟩

/-- The image of a vertex. -/
def vertex (j : Fin (n + 3)) : C :=
  (value φ (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j) (misses_const j)).obj 0

theorem value_obj {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g) (a : Fin (l + 1)) :
    (value φ g hg).obj a = vertex φ (g.toOrderHom a) :=
  (congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0)
    (value_comp φ (SimplexCategory.const ⦋0⦌ ⦋l⦌ a) g hg _ (misses_const _)
      (by ext; rfl))).symm

/-- The image of the edge from a vertex to a later one. -/
def edge {j k : Fin (n + 3)} (h : j ≤ k) (hm : Misses i (SimplexCategory.mkOfLe j k h)) :
    vertex φ j ⟶ vertex φ k :=
  eqToHom (value_obj φ (SimplexCategory.mkOfLe j k h) hm (0 : Fin 2)).symm ≫
    (value φ (SimplexCategory.mkOfLe j k h) hm).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫
      eqToHom (value_obj φ (SimplexCategory.mkOfLe j k h) hm (1 : Fin 2))

omit φ in
theorem Misses.pair {l : ℕ} {g : ⦋l⦌ ⟶ ⦋n + 2⦌} (hg : Misses i g) {a b : Fin (l + 1)}
    (h : a ≤ b) : Misses i (SimplexCategory.mkOfLe (g.toOrderHom a) (g.toOrderHom b)
      (g.toOrderHom.monotone h)) := by
  obtain ⟨d, hd, hg⟩ := hg
  exact ⟨d, hd, fun c ↦ by fin_cases c <;> exact hg _⟩

omit φ in
theorem edge_aux {l : ℕ} {F : ComposableArrows C l} {G : ComposableArrows C 1} {a b : Fin (l + 1)}
    (h : a ≤ b) (e : G = (nerve C).map (SimplexCategory.mkOfLe a b h).op F) {x y : C}
    (p : x = G.obj 0) (q : G.obj 1 = y) (p' : x = F.obj a) (q' : F.obj b = y) :
    eqToHom p ≫ G.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫ eqToHom q =
      eqToHom p' ≫ F.map (homOfLE h) ≫ eqToHom q' := by
  subst e
  rfl

theorem edge_eq {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g) {a b : Fin (l + 1)} (h : a ≤ b) :
    edge φ (g.toOrderHom.monotone h) (hg.pair h) =
      eqToHom (value_obj φ g hg a).symm ≫ (value φ g hg).map (homOfLE h) ≫
        eqToHom (value_obj φ g hg b) := by
  exact edge_aux h (value_comp φ (SimplexCategory.mkOfLe a b h) g hg _ (hg.pair h) (by
    ext c; fin_cases c <;> rfl)) _ _ _ _

theorem edge_self {j k : Fin (n + 3)} (h : j ≤ k) (hm : Misses i (SimplexCategory.mkOfLe j k h))
    (e : j = k) : edge φ h hm = eqToHom (congrArg (vertex φ) e) := by
  subst e
  have := edge_eq φ (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j) (misses_const j) (le_refl (0 : Fin 1))
  refine this.trans ?_
  simp only [homOfLE_refl, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
  rfl

theorem edge_comp {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g) {a b c : Fin (l + 1)}
    (h : a ≤ b) (h' : b ≤ c) :
    edge φ (g.toOrderHom.monotone h) (hg.pair h) ≫ edge φ (g.toOrderHom.monotone h') (hg.pair h') =
      edge φ (g.toOrderHom.monotone (h.trans h')) (hg.pair (h.trans h')) := by
  rw [edge_eq φ g hg h, edge_eq φ g hg h', edge_eq φ g hg (h.trans h')]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, homOfLE_comp]

omit φ in
theorem misses_star {j k : Fin (n + 3)} (h : j ≤ k) (hi : j = i ∨ k = i) :
    Misses i (SimplexCategory.mkOfLe j k h) := by
  obtain ⟨d, hd, hd'⟩ := Fin.exists_ne_and_ne_of_two_lt i (if j = i then k else j) (by omega)
  refine ⟨d, hd, fun c ↦ ?_⟩
  fin_cases c
  · intro e
    change j = d at e
    split_ifs at hd' with hj
    · exact hd (e.symm.trans hj)
    · exact hd' e.symm
  · intro e
    change k = d at e
    split_ifs at hd' with hj
    · exact hd' e.symm
    · exact hd (e.symm.trans (hi.resolve_left hj))

variable [IsGroupoid C]

/-- The arrow from the distinguished vertex to any vertex. -/
noncomputable def star (j : Fin (n + 3)) : vertex φ i ⟶ vertex φ j :=
  if h : i ≤ j then edge φ h (misses_star h (Or.inl rfl))
  else inv (edge φ (le_of_not_ge h) (misses_star (le_of_not_ge h) (Or.inr rfl)))

theorem star_comp {l : ℕ} (g : ⦋l⦌ ⟶ ⦋n + 2⦌) (hg : Misses i g) {a b c : Fin (l + 1)} (h : a ≤ b)
    (hc : g.toOrderHom c = i) :
    star φ (g.toOrderHom a) ≫ edge φ (g.toOrderHom.monotone h) (hg.pair h) =
      star φ (g.toOrderHom b) := by
  subst hc
  have ge : ∀ d (hd : c ≤ d),
      star φ (g.toOrderHom d) = edge φ (g.toOrderHom.monotone hd) (hg.pair hd) :=
    fun d hd ↦ dif_pos _
  have le : ∀ d (hd : d ≤ c),
      star φ (g.toOrderHom d) = inv (edge φ (g.toOrderHom.monotone hd) (hg.pair hd)) := by
    intro d hd
    rw [star]
    split_ifs with h'
    · have e := le_antisymm h' (g.toOrderHom.monotone hd)
      refine IsIso.eq_inv_of_hom_inv_id ?_
      rw [edge_self φ _ _ e, edge_self φ _ _ e.symm]
      simp
    · rfl
  rcases le_total c a with hca | hac
  · rw [ge a hca, ge b (hca.trans h)]
    exact edge_comp φ g hg hca h
  rcases le_total b c with hbc | hcb
  · rw [le a hac, le b hbc, IsIso.inv_comp_eq, IsIso.eq_comp_inv]
    exact edge_comp φ g hg h hbc
  · rw [le a hac, ge b hcb, IsIso.inv_comp_eq]
    exact (edge_comp φ g hg hac hcb).symm

/-- The simplex spanned by the arrows out of the distinguished vertex. -/
noncomputable def filler : ComposableArrows C (n + 2) where
  obj := vertex φ
  map {a b} _ := inv (star φ a) ≫ star φ b

omit φ in
theorem misses_δ {k : Fin (n + 3)} (hk : k ≠ i) :
    Misses i (SimplexCategory.δ k : ⦋n + 1⦌ ⟶ ⦋n + 2⦌) :=
  ⟨k, hk, fun a ↦ Fin.succAbove_ne k a⟩

theorem δ_filler {k : Fin (n + 3)} (hk : k ≠ i) :
    (nerve C).map (SimplexCategory.δ k).op (filler φ) =
      value φ (SimplexCategory.δ k) (misses_δ hk) := by
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hk.symm
  have ho : ∀ v : Fin (n + 2), vertex φ ((SimplexCategory.δ k).toOrderHom v) =
      (value φ (SimplexCategory.δ k) (misses_δ hk)).obj v :=
    fun v ↦ (value_obj φ _ (misses_δ hk) v).symm
  refine CategoryTheory.Functor.ext ho ?_
  intro a b f
  obtain ⟨⟨hab⟩⟩ := f
  have h := star_comp φ _ (misses_δ hk) hab (c := c) hc
  rw [edge_eq φ _ (misses_δ hk) hab, ← IsIso.eq_inv_comp] at h
  exact (show inv (star φ _) ≫ star φ _ = _ from h.symm)

end GroupoidNerve

/-- The nerve of a groupoid is a Kan complex. -/
theorem kanComplex_nerve (C : Type w) [Category.{w} C] [IsGroupoid C] :
    SSet.KanComplex (nerve C) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    obtain ⟨k, hk⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.σ (0 : Fin 1) ≫ f k hk, fun j hj ↦ ?_⟩
    obtain rfl : j = k := by omega
    rw [← Category.assoc, show SSet.stdSimplex.δ j ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 _ from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  | succ n =>
    refine ⟨SSet.yonedaEquiv.symm (GroupoidNerve.filler hf.desc), fun k hk ↦ ?_⟩
    rw [← hf.ι_desc k hk]
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ k).trans
      ((congrArg ((nerve C).δ k) (Equiv.apply_symm_apply _ _)).trans
        ((GroupoidNerve.δ_filler hf.desc hk).trans ?_))
    rfl

/-- The components of the nerve of a groupoid are its isomorphism classes. -/
theorem π₀_mk_eq_iff_nonempty_iso {C : Type w} [Category.{w} C] [IsGroupoid C]
    (x y : ComposableArrows C 0) :
    SSet.π₀.mk (X := nerve C) x = SSet.π₀.mk y ↔ Nonempty (x.obj 0 ≅ y.obj 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ SSet.π₀.sound (nerve.homEquiv.symm e.hom)⟩
  have := congrArg (SSet.π₀.lift (X := nerve C)
    (fun z ↦ Quotient.mk (isIsomorphicSetoid C) ((z : ComposableArrows C 0).obj 0))
    (fun z z' e ↦ Quotient.sound
      ⟨@asIso _ _ _ _ (nerve.homEquiv e) (IsGroupoid.all_isIso _)⟩)) h
  exact Quotient.exact this

end BraidedDualizability.BrTensModel.Universe
