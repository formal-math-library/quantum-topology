import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.CutCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Product

/-!
# Homomorphisms of a space cut along a collared wall

Let `e : Y × ℝ → X` be an open embedding whose middle level is a closed wall, and `R` the
complement of the wall. A homomorphism of the fundamental group of `R` and a value `t` for a loop
that crosses the wall once give a homomorphism of the fundamental group of `X` exactly when `t`
carries the values on loops pushed to one side to those on the loops pushed to the other, and then
it is unique.

## Main results

* `Canon.Collar.relation`, `Canon.Collar.existsUnique_hom`.
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Y × ℝ, X)}

/-- Path classes of a product with a simply connected space are equal if their projections to the
other factor are. -/
theorem prodClass_ext {J : Type*} [TopologicalSpace J] [SimplyConnectedSpace J] {a b : Y × J}
    {γ δ : Quotient a b} (h : Path.Homotopic.projLeft γ = Path.Homotopic.projLeft δ) : γ = δ := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ, h]
  exact congrArg _ (Subsingleton.elim _ _)

private lemma refl_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : Continuous f) (a : A) : (Path.refl a).map hf = Path.refl (f a) := rfl

/-- The complement of the middle level of a collar. -/
abbrev rest (e : C(Y × ℝ, X)) : Set X := (e '' (univ ×ˢ {0}))ᶜ

lemma apply_mem_rest (he : IsOpenEmbedding e) (y : Y) {s : ℝ} (hs : s ≠ 0) : e (y, s) ∈ rest e := by
  rintro ⟨z, hz, h⟩
  exact hs (((congrArg Prod.snd (he.injective h)).symm.trans hz.2))

/-- The part of a collar over a set of levels that avoids the middle, inside the complement of
the wall. -/
def side (he : IsOpenEmbedding e) {J : Set ℝ} (hJ : (0 : ℝ) ∉ J) : C(Y × J, rest e) where
  toFun z := ⟨e (z.1, z.2), apply_mem_rest he z.1 fun h => hJ (h ▸ z.2.2)⟩
  continuous_toFun := (e.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- A level of the collar, inside the complement of the wall. -/
def level (he : IsOpenEmbedding e) {s : ℝ} (hs : s ≠ 0) : C(Y, rest e) where
  toFun y := ⟨e (y, s), apply_mem_rest he y hs⟩
  continuous_toFun := (e.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The inclusion of the complement of the wall. -/
def incl (e : C(Y × ℝ, X)) : C(rest e, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the fundamental group of the complement of the wall, based at the positive
level. -/
def inclHom (he : IsOpenEmbedding e) (y₀ : Y) :
    FundamentalGroup (rest e) (level he one_ne_zero y₀) →* FundamentalGroup X (e (y₀, 1)) :=
  FundamentalGroup.map (incl e) _

variable (he : IsOpenEmbedding e) (y₀ : Y)
  (β : Path (level he (neg_ne_zero.2 one_ne_zero) y₀ : rest e) (level he one_ne_zero y₀))

/-- The path `β` in the space. -/
def back : Path (e (y₀, -1)) (e (y₀, 1)) where
  toFun u := (β u : X)
  source' := congrArg Subtype.val β.source
  target' := congrArg Subtype.val β.target

/-- The loop that crosses the wall once and comes back by `β`. -/
def crossing : FundamentalGroup X (e (y₀, 1)) :=
  FundamentalGroup.fromPath (mk ((((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).map
    e.continuous).trans (back he y₀ β)))

/-- A loop of the wall pushed to the positive side. -/
def pushPlus (c : Path y₀ y₀) : FundamentalGroup (rest e) (level he one_ne_zero y₀) :=
  FundamentalGroup.fromPath (mk (c.map (level he one_ne_zero).continuous))

/-- A loop of the wall pushed to the negative side and brought to the positive base point. -/
def pushMinus (c : Path y₀ y₀) : FundamentalGroup (rest e) (level he one_ne_zero y₀) :=
  FundamentalGroup.fromPath
    (mk (β.symm.trans ((c.map (level he (neg_ne_zero.2 one_ne_zero)).continuous).trans β)))

/-- The crossing loop carries loops pushed to one side to the loops pushed to the other. -/
theorem relation (c : Path y₀ y₀) :
    crossing he y₀ β * inclHom he y₀ (pushPlus he y₀ c) =
      inclHom he y₀ (pushMinus he y₀ β c) * crossing he y₀ β := by
  let v := (Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))
  have h : (mk (c.prod (Path.refl (1 : ℝ)))).trans (mk v) =
      (mk v).trans (mk (c.prod (Path.refl (-1 : ℝ)))) := by
    refine prodClass_ext ?_
    simp only [v, ← Path.Homotopic.prod_lift, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.projLeft_prod, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have h' := congrArg (fun γ => γ.map e) h
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans] at h'
  let cp : Path (e (y₀, 1)) (e (y₀, 1)) := (c.prod (Path.refl (1 : ℝ))).map e.continuous
  let cm : Path (e (y₀, -1)) (e (y₀, -1)) := (c.prod (Path.refl (-1 : ℝ))).map e.continuous
  have hp : inclHom he y₀ (pushPlus he y₀ c) = FundamentalGroup.fromPath (mk cp) := rfl
  have hm : inclHom he y₀ (pushMinus he y₀ β c) =
      FundamentalGroup.fromPath (mk ((back he y₀ β).symm.trans (cm.trans (back he y₀ β)))) := by
    exact congrArg (fun q => FundamentalGroup.fromPath (mk q))
      ((Path.map_trans _ _ (incl e).continuous).trans
        (congrArg₂ Path.trans (Path.map_symm _ (incl e).continuous)
          (Path.map_trans _ _ (incl e).continuous)))
  rw [hp, hm]
  show (mk cp).trans (mk ((v.map e.continuous).trans (back he y₀ β))) =
    (mk ((v.map e.continuous).trans (back he y₀ β))).trans
      (mk ((back he y₀ β).symm.trans (cm.trans (back he y₀ β))))
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] at h' ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (mk (back he y₀ β))]
  simp only [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (Path.Homotopic.Quotient.trans · (mk (back he y₀ β))) h'

section Hom

variable {G : Type*} [Group G]

/-- Values on the path classes of the complement of the wall seen through a side of the collar:
they are determined by those at one level and the vertical ones. -/
private lemma value_side {J : Set ℝ} (hJ : (0 : ℝ) ∉ J) [SimplyConnectedSpace J]
    (Φ : ∀ a b : rest e, Quotient a b → G)
    (hΦ : ∀ (a b c : rest e) (γ : Quotient a b) (δ : Quotient b c),
      Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ) (c : J) :
    ∃ V : Y × J → G, (∀ y, V (y, c) = 1) ∧ ∀ (a b : Y × J) (q : Path a b),
      Φ _ _ (mk (q.map (side he hJ).continuous)) =
        V b * Φ _ _ (mk ((q.map continuous_fst).map (level he (s := (c : ℝ))
          fun h => hJ (h ▸ c.2)).continuous)) * (V a)⁻¹ := by
  let T : ∀ z : Y × J, Path (z.1, c) z := fun z =>
    (Path.refl z.1).prod (PathConnectedSpace.somePath c z.2)
  refine ⟨fun z => Φ _ _ (mk ((T z).map (side he hJ).continuous)), fun y => ?_, fun a b q => ?_⟩
  · have h : mk (T (y, c)) = mk (Path.refl (y, c)) := prodClass_ext (by
      simp only [T, ← Path.Homotopic.prod_lift, Path.Homotopic.projLeft_prod]
      rfl)
    have h1 := congrArg (fun γ : Quotient (y, c) (y, c) => γ.map (side he hJ)) h
    simp only [← Path.Homotopic.Quotient.mk_map] at h1
    have h2 := hΦ _ _ _ (mk ((T (y, c)).map (side he hJ).continuous))
      (mk ((T (y, c)).map (side he hJ).continuous))
    dsimp only
    rw [h1] at h2 ⊢
    rw [refl_map, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at h2
    rw [refl_map, Path.Homotopic.Quotient.mk_refl]
    exact right_eq_mul.1 h2
  have h : (mk (T a)).trans (mk q) =
      (mk ((q.map continuous_fst).prod (Path.refl c))).trans (mk (T b)) := by
    refine prodClass_ext ?_
    have hq : mk q = Path.Homotopic.prod (mk (q.map continuous_fst)) (mk (q.map continuous_snd)) :=
      congrArg mk (Path.ext (funext fun t => rfl))
    rw [hq]
    simp only [T, ← Path.Homotopic.prod_lift, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.projLeft_prod, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have h' := congrArg (fun γ : Quotient (a.1, c) b => γ.map (side he hJ)) h
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans] at h'
  simp only [Path.Homotopic.Quotient.mk_trans] at h'
  have h2 := congrArg (Φ _ _) h'
  rw [hΦ, hΦ] at h2
  rw [eq_mul_inv_of_mul_eq h2]
  rfl

variable [LocallyPathConnectedSpace X] [PathConnectedSpace Y]

/-- A homomorphism of the fundamental group of the complement of the wall and a compatible value
at the crossing loop extend to the fundamental group of the space. -/
theorem exists_hom (hclosed : IsClosed (e '' (univ ×ˢ {0}))) (hR : IsPathConnected (rest e))
    (hsmall : ∀ U : Set X, IsOpen U → ∀ x : U, ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a),
      (∀ t, l t ∈ V) → l.Homotopic (Path.refl a))
    (ψ : FundamentalGroup (rest e) (level he one_ne_zero y₀) →* G) (t : G)
    (ht : ∀ c, t * ψ (pushPlus he y₀ c) = ψ (pushMinus he y₀ β c) * t) :
    ∃ ρ : FundamentalGroup X (e (y₀, 1)) →* G,
      (∀ a, ρ (inclHom he y₀ a) = ψ a) ∧ ρ (crossing he y₀ β) = t := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hR
  let P : rest e := level he one_ne_zero y₀
  obtain ⟨τ, hτ⟩ : ∃ τ : ∀ a : rest e, Path P a, τ P = Path.refl P :=
    ⟨Function.update (fun a => PathConnectedSpace.somePath P a) P (Path.refl P),
      Function.update_self _ _ _⟩
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_pathValue_of_hom ψ τ fun _ => 1
  have hΦloop : ∀ γ : Quotient P P, Φ P P γ = ψ (FundamentalGroup.fromPath γ) := fun γ => by
    rw [hΦv, hτ, one_mul, inv_one, mul_one, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans,
      show (Path.Homotopic.Quotient.refl P).symm = Path.Homotopic.Quotient.refl P by
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm],
      Path.Homotopic.Quotient.trans_refl]
  -- the two levels
  let Lp : ∀ {a b : Y}, Path a b → G := fun {_ _} d =>
    Φ _ _ (mk (d.map (level he one_ne_zero).continuous))
  let Lm : ∀ {a b : Y}, Path a b → G := fun {_ _} d =>
    Φ _ _ (mk (d.map (level he (neg_ne_zero.2 one_ne_zero)).continuous))
  have hL : ∀ {s : ℝ} (hs : s ≠ 0) {a b c : Y} (d : Path a b) (d' : Path b c),
      Φ _ _ (mk ((d.trans d').map (level he hs).continuous)) =
        Φ _ _ (mk (d'.map (level he hs).continuous)) *
          Φ _ _ (mk (d.map (level he hs).continuous)) := by
    intro s hs a b c d d'
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hΦ]
  have hrefl : ∀ (a : rest e), Φ a a (mk (Path.refl a)) = 1 := fun a => by
    have := hΦ a a a (mk (Path.refl a)) (mk (Path.refl a))
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at this
    rw [Path.Homotopic.Quotient.mk_refl]
    exact right_eq_mul.1 this
  have hsymm : ∀ {a b : rest e} (d : Path a b), Φ _ _ (mk d.symm) = (Φ _ _ (mk d))⁻¹ :=
    fun {a b} d => by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hΦ, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
        ← Path.Homotopic.Quotient.mk_refl, hrefl]
  set w₀ : G := (Φ _ _ (mk β))⁻¹ * t with hw₀
  have hloop : ∀ c : Path y₀ y₀, Lm c * w₀ = w₀ * Lp c := fun c => by
    have h := ht c
    rw [show ψ (pushPlus he y₀ c) = Lp c from (hΦloop _).symm,
      show ψ (pushMinus he y₀ β c) = Φ _ _ (mk β) * Lm c * (Φ _ _ (mk β))⁻¹ by
        rw [← hsymm, ← hΦ, ← hΦ, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_trans]
        exact (hΦloop _).symm] at h
    rw [hw₀, mul_assoc _ t, h]
    group
  let ω : ∀ y, Path y₀ y := fun y => PathConnectedSpace.somePath y₀ y
  let w : Y → G := fun y => Lm (ω y) * w₀ * (Lp (ω y))⁻¹
  have hLs : ∀ {s : ℝ} (hs : s ≠ 0) {a b : Y} (d : Path a b),
      Φ _ _ (mk (d.symm.map (level he hs).continuous)) =
        (Φ _ _ (mk (d.map (level he hs).continuous)))⁻¹ := by
    intro s hs a b d
    rw [← hsymm]; rfl
  have hw : ∀ {a b : Y} (d : Path a b), Lm d * w a = w b * Lp d := fun {a b} d => by
    have h := hloop (((ω a).trans d).trans (ω b).symm)
    simp only [Lm, Lp, hL, hLs, w] at h ⊢
    have h2 := congrArg (fun x => Φ _ _ (mk ((ω b).map (level he (neg_ne_zero.2
      one_ne_zero)).continuous)) * x *
      (Φ _ _ (mk ((ω a).map (level he one_ne_zero).continuous)))⁻¹) h
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h2 ⊢
    exact h2
  have hw₁ : w y₀ = w₀ := by
    show Lm (ω y₀) * w₀ * (Lp (ω y₀))⁻¹ = w₀
    rw [hloop, mul_inv_cancel_right]
  -- the two sides
  have hJp : (0 : ℝ) ∉ Ioi (0 : ℝ) := notMem_Ioi.2 le_rfl
  have hJm : (0 : ℝ) ∉ Iio (0 : ℝ) := notMem_Iio.2 le_rfl
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi 0).contractibleSpace ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  have : ContractibleSpace (Iio (0 : ℝ)) :=
    (convex_Iio 0).contractibleSpace ⟨-1, show (-1 : ℝ) < 0 from neg_one_lt_zero⟩
  obtain ⟨Vp, hVp₁, hVp⟩ := value_side he hJp Φ hΦ ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  obtain ⟨Vm, hVm₁, hVm⟩ := value_side he hJm Φ hΦ ⟨-1, show (-1 : ℝ) < 0 from neg_one_lt_zero⟩
  -- the collar
  let H := he.isEmbedding.toHomeomorph
  let z : C(range e, Y × ℝ) := ⟨H.symm, H.symm.continuous⟩
  have hz : ∀ a : range e, e (z a) = a := fun a => congrArg Subtype.val (H.apply_symm_apply a)
  let π : C(range e, Y) := ContinuousMap.fst.comp z
  let k : Y × ℝ → G := fun u =>
    if hs : 0 < u.2 then Vp (u.1, ⟨u.2, hs⟩)
    else if hs' : u.2 < 0 then Vm (u.1, ⟨u.2, hs'⟩) * w u.1 else 1
  let h : range e → G := fun a => k (z a)
  let Φ' : ∀ a b : range e, Quotient a b → G := fun a b γ =>
    h b * Φ _ _ ((γ.map π).map (level he one_ne_zero)) * (h a)⁻¹
  have hΦ' : ∀ (a b c : range e) (γ : Quotient a b) (δ : Quotient b c),
      Φ' a c (γ.trans δ) = Φ' b c δ * Φ' a b γ := fun a b c γ δ => by
    have e1 : ((γ.trans δ).map π).map (level he one_ne_zero) =
        ((γ.map π).map (level he one_ne_zero)).trans ((δ.map π).map (level he one_ne_zero)) := by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
    simp only [Φ', e1, hΦ]
    group
  have hagree : ∀ (a b : rest e) (a' b' : range e) (p : Path a b) (q : Path a' b'),
      (∀ u, (p u : X) = q u) → Φ a b (mk p) = Φ' a' b' (mk q) := by
    intro a b a' b' p q hpq
    have hne : ∀ u, (z (q u)).2 ≠ 0 := fun u h0 =>
      (p u).2 ⟨z (q u), ⟨trivial, h0⟩, (hz _).trans (hpq u).symm⟩
    have hcont : Continuous fun u => (z (q u)).2 :=
      continuous_snd.comp (z.continuous.comp q.continuous)
    have hsign : (∀ u, 0 < (z (q u)).2) ∨ ∀ u, (z (q u)).2 < 0 := by
      rcases (hne 0).lt_or_gt with h0 | h0
      · refine .inr fun u => (hne u).lt_or_gt.resolve_right fun hu => ?_
        obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ u)
          hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨h0.le, hu.le⟩)
        exact hne v hv
      · refine .inl fun u => (hne u).lt_or_gt.resolve_left fun hu => ?_
        obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ 0)
          hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨hu.le, h0.le⟩)
        exact hne v hv
    have hcast : ∀ (a₁ b₁ : rest e) (p₁ : Path a₁ b₁), (∀ u, p₁ u = p u) →
        Φ a₁ b₁ (mk p₁) = Φ a b (mk p) := by
      intro a₁ b₁ p₁ h
      obtain rfl : a₁ = a := by simpa using h 0
      obtain rfl : b₁ = b := by simpa using h 1
      rw [show p₁ = p from Path.ext (funext h)]
    rcases hsign with hs | hs
    · let q' : Path ((z a').1, (⟨(z a').2, by simpa using hs 0⟩ : Ioi (0 : ℝ)))
          ((z b').1, ⟨(z b').2, by simpa using hs 1⟩) :=
        { toFun := fun u => ((z (q u)).1, ⟨(z (q u)).2, hs u⟩)
          continuous_toFun := ((continuous_fst.comp (z.continuous.comp q.continuous))).prodMk
            (hcont.subtype_mk _)
          source' := by simp
          target' := by simp }
      rw [← hcast _ _ (q'.map (side he hJp).continuous) fun u => Subtype.ext
        ((hz (q u)).trans (hpq u).symm), hVp]
      simp only [Φ', h, k, show 0 < (z b').2 by simpa using hs 1,
        show 0 < (z a').2 by simpa using hs 0, dif_pos]
      rfl
    · let q' : Path ((z a').1, (⟨(z a').2, by simpa using hs 0⟩ : Iio (0 : ℝ)))
          ((z b').1, ⟨(z b').2, by simpa using hs 1⟩) :=
        { toFun := fun u => ((z (q u)).1, ⟨(z (q u)).2, hs u⟩)
          continuous_toFun := ((continuous_fst.comp (z.continuous.comp q.continuous))).prodMk
            (hcont.subtype_mk _)
          source' := by simp
          target' := by simp }
      have ha : (z a').2 < 0 := by simpa using hs 0
      have hb : (z b').2 < 0 := by simpa using hs 1
      rw [← hcast _ _ (q'.map (side he hJm).continuous) fun u => Subtype.ext
        ((hz (q u)).trans (hpq u).symm), hVm]
      simp only [Φ', h, k, dif_pos ha, dif_pos hb, dif_neg (not_lt.2 ha.le),
        dif_neg (not_lt.2 hb.le)]
      show _ * Lm (q'.map continuous_fst) * _ = _ * _ * Lp (q'.map continuous_fst) * _
      rw [mul_inv_rev, mul_assoc (Vm _) (w _), ← hw]
      group
  obtain ⟨Ψ, hΨ, hΨR, hΨB⟩ := exists_pathValue_of_two_open hclosed.isOpen_compl he.isOpen_range
    (fun x => or_iff_not_imp_left.2 fun hx => image_subset_range _ _ (not_not.1 hx))
    (hsmall _ hclosed.isOpen_compl) (hsmall _ he.isOpen_range) Φ hΦ Φ' hΦ' hagree
  refine ⟨MonoidHom.mk' (fun γ => Ψ _ _ γ) fun γ δ => hΨ _ _ _ _ _, fun a => ?_, ?_⟩
  · exact (hΨR P P a).trans (hΦloop a)
  let v : Path (H (y₀, (1 : ℝ))) (H (y₀, -1)) :=
    ((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).map H.continuous
  show Ψ _ _ (crossing he y₀ β) = t
  refine (hΨ _ _ _ (mk (v.map continuous_subtype_val)) (mk (back he y₀ β))).trans ?_
  refine (congrArg₂ (· * ·) ((congrArg (Ψ _ _) (congrArg mk (Path.ext rfl))).trans
    (hΨR _ _ (mk β))) (hΨB _ _ (mk v))).trans ?_
  have hπ : (mk v).map π = mk ((Path.refl y₀).cast (congrArg Prod.fst (H.symm_apply_apply _))
      (congrArg Prod.fst (H.symm_apply_apply _))) :=
    congrArg mk (Path.ext (funext fun u => congrArg Prod.fst (H.symm_apply_apply _)))
  have h1 : h (H (y₀, 1)) = 1 :=
    (congrArg k (H.symm_apply_apply _)).trans ((dif_pos one_pos).trans (hVp₁ _))
  have h2 : h (H (y₀, -1)) = w₀ := by
    refine (congrArg k (H.symm_apply_apply _)).trans ((dif_neg (by norm_num)).trans
      ((dif_pos (by norm_num)).trans ?_))
    rw [hw₁]
    exact mul_eq_right.2 (hVm₁ _)
  have h3 : Φ _ _ (((mk v).map π).map (level he one_ne_zero)) = 1 := by
    rw [hπ]
    have key : ∀ (y y' : Y) (h : y = y₀) (h' : y' = y₀),
        Φ _ _ ((mk ((Path.refl y₀).cast h h')).map (level he one_ne_zero)) = 1 := by
      intro y y' h h'
      subst h h'
      exact hrefl _
    exact key _ _ _ _
  simp only [Φ', h1, h2, h3, hw₀]
  group

omit [LocallyPathConnectedSpace X] [PathConnectedSpace Y] in
include he in
/-- The wall has empty interior, so its complement is dense. -/
theorem dense_rest : Dense (rest e) := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  by_cases hxR : x ∈ rest e
  · exact ⟨x, hx, hxR⟩
  obtain ⟨⟨y, s⟩, -, rfl⟩ := not_not.1 hxR
  have hc : ContinuousAt (fun u : ℝ => e (y, u)) s := by fun_prop
  obtain ⟨u, huU, hu⟩ := ((Eventually.filter_mono nhdsWithin_le_nhds
    (hc.preimage_mem_nhds (hU.mem_nhds hx))).and
      (self_mem_nhdsWithin : {s}ᶜ ∈ 𝓝[≠] s)).exists
  refine ⟨_, huU, fun ⟨z, hz, hze⟩ => hu ?_⟩
  obtain ⟨z', hz', hze'⟩ := not_not.1 hxR
  rw [show s = z'.2 from congrArg Prod.snd (he.injective hze'.symm), hz'.2,
    show u = z.2 from congrArg Prod.snd (he.injective hze.symm), hz.2]
  rfl

/-- The extension is determined by its values on the complement of the wall and at the crossing
loop. -/
theorem hom_ext (hclosed : IsClosed (e '' (univ ×ˢ {0}))) (hR : IsPathConnected (rest e))
    {ρ ρ' : FundamentalGroup X (e (y₀, 1)) →* G}
    (h : ∀ a, ρ (inclHom he y₀ a) = ρ' (inclHom he y₀ a))
    (hg : ρ (crossing he y₀ β) = ρ' (crossing he y₀ β)) : ρ = ρ' := by
  let S := MonoidHom.eqLocus ρ ρ'
  have hN : ∀ i : Bool, IsOpen (bif i then range e else rest e) := fun i => by
    cases i
    exacts [hclosed.isOpen_compl, he.isOpen_range]
  have hx₀ : e (y₀, 1) ∈ rest e := apply_mem_rest he y₀ one_ne_zero
  have hRloop : ∀ p : Path (e (y₀, 1)) (e (y₀, 1)), range p ⊆ rest e →
      FundamentalGroup.fromPath (mk p) ∈ S := fun p hp => by
    let p' : Path (level he one_ne_zero y₀) (level he one_ne_zero y₀) :=
      { toFun := fun u => ⟨p u, hp ⟨u, rfl⟩⟩
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact h (FundamentalGroup.fromPath (mk p'))
  suffices hS : {γ : FundamentalGroup X (e (y₀, 1)) | ∃ i a b, IsEdgeLoop (rest e)
    (bif i then range e else rest e) a b γ} ⊆
      (S : Set (FundamentalGroup X (e (y₀, 1)))) from MonoidHom.ext fun γ =>
    (Subgroup.closure_le S).2 hS (closure_edgeLoop_eq_top hN
      (fun x => (em (x ∈ rest e)).elim (fun hx => ⟨false, hx⟩)
        fun hx => ⟨true, image_subset_range _ _ (not_not.1 hx)⟩) hR (dense_rest he) hx₀ ▸
      Subgroup.mem_top γ)
  rintro γ ⟨i, a, b, pa, p, pb, hpa, hp, hpb, rfl⟩
  cases i
  · refine hRloop _ ?_
    rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset hpa hp) hpb
  -- a path in the collar is homotopic to one that moves in two levels and crosses once
  let H := he.isEmbedding.toHomeomorph
  obtain ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩ : (∃ za, e za = a) ∧ ∃ zb, e zb = b :=
    ⟨by simpa using hp ⟨0, rfl⟩, by simpa using hp ⟨1, rfl⟩⟩
  subst hza hzb
  let p' : Path za zb :=
    { toFun := fun u => H.symm ⟨p u, hp ⟨u, rfl⟩⟩
      source' := (H.symm_apply_eq).2 (Subtype.ext p.source)
      target' := (H.symm_apply_eq).2 (Subtype.ext p.target) }
  have hp' : p'.map e.continuous = p :=
    Path.ext (funext fun u => congrArg Subtype.val (H.apply_symm_apply _))
  obtain ⟨ya, sa⟩ := za
  obtain ⟨yb, sb⟩ := zb
  have hne : ∀ {y : Y} {s : ℝ}, e (y, s) ∈ rest e → s ≠ 0 := fun hmem h0 =>
    hmem ⟨(_, _), ⟨trivial, h0⟩, rfl⟩
  have hsa : sa ≠ 0 := hne (hpa ⟨1, pa.target⟩)
  have hsb : sb ≠ 0 := hne (hpb ⟨0, pb.source⟩)
  -- a path on one side from the level `±1` at `y₀`
  have hside : ∀ {y : Y} {s : ℝ}, s ≠ 0 → ∀ δ : Path y₀ y, ∀ ε : ℝ,
      (0 < s ∧ ε = 1 ∨ s < 0 ∧ ε = -1) → range ((δ.prod (Path.segment ε s)).map e.continuous) ⊆
        rest e := by
    rintro y s - δ ε hε _ ⟨u, rfl⟩
    refine apply_mem_rest he (δ u) fun h0 => ?_
    have hu := (u : I).2
    change AffineMap.lineMap ε s (u : ℝ) = 0 at h0
    rw [AffineMap.lineMap_apply_ring'] at h0
    rcases hε with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · nlinarith [mul_nonneg hu.1 hs.le, mul_nonneg (sub_nonneg.2 hu.2) hs.le, hu.1, hu.2]
    · nlinarith [mul_nonneg hu.1 (neg_nonneg.2 hs.le),
        mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 hs.le), hu.1, hu.2]
  let δb : Path y₀ yb := PathConnectedSpace.somePath y₀ yb
  let δa : Path y₀ ya := δb.trans (p'.map continuous_fst).symm
  obtain ⟨εa, hεa⟩ : ∃ ε : ℝ, 0 < sa ∧ ε = 1 ∨ sa < 0 ∧ ε = -1 := hsa.lt_or_gt.elim
    (fun h => ⟨-1, .inr ⟨h, rfl⟩⟩) fun h => ⟨1, .inl ⟨h, rfl⟩⟩
  obtain ⟨εb, hεb⟩ : ∃ ε : ℝ, 0 < sb ∧ ε = 1 ∨ sb < 0 ∧ ε = -1 := hsb.lt_or_gt.elim
    (fun h => ⟨-1, .inr ⟨h, rfl⟩⟩) fun h => ⟨1, .inl ⟨h, rfl⟩⟩
  let Qa := δa.prod (Path.segment εa sa)
  let Qb := δb.prod (Path.segment εb sb)
  let V := (Path.refl y₀).prod (Path.segment εa εb)
  have hmid : mk p' = ((mk Qa).symm.trans (mk V)).trans (mk Qb) := by
    refine prodClass_ext ?_
    have hq : mk p' = Path.Homotopic.prod (mk (p'.map continuous_fst))
        (mk (p'.map continuous_snd)) :=
      congrArg mk (Path.ext (funext fun u => rfl))
    have hs : (mk Qa).symm = Path.Homotopic.prod (mk δa.symm) (mk (Path.segment εa sa).symm) :=
      congrArg mk (Path.ext (funext fun u => rfl))
    rw [hq, hs]
    simp only [V, Qb, δa, ← Path.Homotopic.prod_lift, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.projLeft_prod, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.trans_symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans]
  let A : Path (e (y₀, 1)) (e (y₀, εa)) := pa.trans (Qa.map e.continuous).symm
  let B : Path (e (y₀, εb)) (e (y₀, 1)) := (Qb.map e.continuous).trans pb
  have hA : range A ⊆ rest e := by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset hpa (hside hsa _ _ hεa)
  have hB : range B ⊆ rest e := by
    rw [Path.trans_range]
    exact union_subset (hside hsb _ _ hεb) hpb
  have hγ : FundamentalGroup.fromPath (mk ((pa.trans p).trans pb)) =
      FundamentalGroup.fromPath ((mk A).trans ((mk (V.map e.continuous)).trans (mk B))) := by
    refine congrArg FundamentalGroup.fromPath ?_
    have h1 := congrArg (fun γ => γ.map e) hmid
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans, hp'] at h1
    simp only [A, B, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1 ⊢
    simp only [h1, Path.Homotopic.Quotient.trans_assoc]
    rfl
  show FundamentalGroup.fromPath (mk ((pa.trans p).trans pb)) ∈ S
  rw [hγ]
  have hmul : ∀ {γ δ : Quotient (e (y₀, (1 : ℝ))) (e (y₀, 1))},
      FundamentalGroup.fromPath γ ∈ S → FundamentalGroup.fromPath δ ∈ S →
        FundamentalGroup.fromPath (γ.trans δ) ∈ S := fun hγ hδ => S.mul_mem hδ hγ
  let β' := back he y₀ β
  have hβ : range β' ⊆ rest e := range_subset_iff.2 fun u => (β u).2
  have hv : FundamentalGroup.fromPath ((mk (((Path.refl y₀).prod
      (Path.segment (1 : ℝ) (-1))).map e.continuous)).trans (mk β')) ∈ S := hg
  clear_value A B
  have hVrefl : ∀ h : εa = εb, mk (V.map e.continuous) =
      (Path.Homotopic.Quotient.refl (e (y₀, εa))).cast rfl (by rw [h]) := fun h => by
    subst εb
    have : mk V = mk (Path.refl (y₀, εa)) := prodClass_ext (by
      simp only [V, ← Path.Homotopic.prod_lift, Path.Homotopic.projLeft_prod]
      rfl)
    have := congrArg (fun γ => γ.map e) this
    simp only [← Path.Homotopic.Quotient.mk_map, refl_map] at this
    simpa [Path.Homotopic.Quotient.mk_refl] using this
  rcases hεa with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hεb with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [hVrefl rfl]
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact hRloop _ (by rw [Path.trans_range]; exact union_subset hA hB)
  · have hB' := hRloop (β'.symm.trans B) (by
      rw [Path.trans_range, Path.symm_range]; exact union_subset hβ hB)
    have := hmul (hmul (hRloop A hA) hv) hB'
    convert this using 2
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk β')]
    simp
    rfl
  · have hA' := hRloop (A.trans β') (by
      rw [Path.trans_range]; exact union_subset hA hβ)
    have hv' := S.inv_mem hv
    rw [FundamentalGroup.inv_def, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm] at hv'
    have := hmul (hmul hA' hv') (hRloop B hB)
    convert this using 2
    have hV : mk (V.map e.continuous) =
        (mk (((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).map e.continuous)).symm := by
      have : mk V = mk ((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).symm := prodClass_ext (by
        rw [show ((Path.refl y₀).prod (Path.segment (1 : ℝ) (-1))).symm =
          (Path.refl y₀).prod (Path.segment (1 : ℝ) (-1)).symm from Path.ext (funext fun u => rfl)]
        simp only [V, ← Path.Homotopic.prod_lift, Path.Homotopic.projLeft_prod])
      have := congrArg (fun γ => γ.map e) this
      simpa [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm] using this
    rw [hV]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk β')]
    simp
  · rw [hVrefl rfl]
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact hRloop _ (by rw [Path.trans_range]; exact union_subset hA hB)

/-- The universal property of the cut along a collared wall. -/
theorem existsUnique_hom (hclosed : IsClosed (e '' (univ ×ˢ {0}))) (hR : IsPathConnected (rest e))
    (hsmall : ∀ U : Set X, IsOpen U → ∀ x : U, ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a),
      (∀ t, l t ∈ V) → l.Homotopic (Path.refl a))
    (ψ : FundamentalGroup (rest e) (level he one_ne_zero y₀) →* G) (t : G)
    (ht : ∀ c, t * ψ (pushPlus he y₀ c) = ψ (pushMinus he y₀ β c) * t) :
    ∃! ρ : FundamentalGroup X (e (y₀, 1)) →* G,
      (∀ a, ρ (inclHom he y₀ a) = ψ a) ∧ ρ (crossing he y₀ β) = t := by
  obtain ⟨ρ, hρ, hρt⟩ := exists_hom he y₀ β hclosed hR hsmall ψ t ht
  exact ⟨ρ, ⟨hρ, hρt⟩, fun ρ' h => hom_ext he y₀ β hclosed hR
    (fun a => (h.1 a).trans (hρ a).symm) (h.2.trans hρt.symm)⟩

end Hom

end Canon.Collar

end
