import Canon.Other.Proofs.Lemmas.TQFT.Extended.Cut
import Canon.Other.Proofs.TQFT.Extended.Tagging.Basic

/-!
# Disjoint unions of signed submanifolds by tagging

A tagging of `V` in `V'` makes a disjoint union of any two signed submanifolds of `V`, which
commutes with cylinders, translations and shears when the tags do not involve those coordinates.

## Main definitions

* `SignedSubmanifold.Tagging.union`: the union of the tagged copies.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

namespace Retractable

variable (G : Retractable V V') {M N : SignedSubmanifold ε d V}

/-- A point is in the image iff its preimage candidate is a preimage in the submanifold. -/
theorem mem_map_iff (hM : M.carrier ⊆ G.source) {q : V'} :
    q ∈ (M.map G hM).carrier ↔ G.toFun (G.invFun q) = q ∧ G.invFun q ∈ M.carrier := by
  refine ⟨?_, fun h => ⟨_, h.2, h.1⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [G.left_inv x (hM hx)]
  exact ⟨rfl, hx⟩

/-- A frame of the image has the sign of the frame it comes from. -/
theorem hasSign_map_iff (hM : M.carrier ⊆ G.source) {q : V'} {w : Fin d → V'} {a : ε} :
    (M.map G hM).HasSign q w a ↔ G.toFun (G.invFun q) = q ∧
      fderiv ℝ G.toFun (G.invFun q) ∘ (fderiv ℝ G.invFun q ∘ w) = w ∧
        M.HasSign (G.invFun q) (fderiv ℝ G.invFun q ∘ w) a := by
  constructor
  · rintro ⟨x, hx, rfl, hw, ha⟩
    rw [G.left_inv x (hM hx)]
    exact ⟨rfl, ((G.isTangentFrame_iff hM hx).1 hw).2, ha⟩
  · rintro ⟨hq, hd, ha⟩
    have hx := (M.isTangentFrame ha).1
    refine ⟨_, hx, hq.symm, ?_, ha⟩
    rw [← hq]
    refine (G.isTangentFrame_iff hM hx).2 ⟨?_, ?_⟩ <;> rw [hq]
    exacts [M.isTangentFrame ha, hd]

/-- The image of a signed frame has the same sign. -/
theorem hasSign_map_apply (hM : M.carrier ⊆ G.source) {p : V} {v : Fin d → V} {a : ε}
    (h : M.HasSign p v a) : (M.map G hM).HasSign (G.toFun p) (fderiv ℝ G.toFun p ∘ v) a := by
  have hp := hM (M.isTangentFrame h).1
  have hback : fderiv ℝ G.invFun (G.toFun p) ∘ (fderiv ℝ G.toFun p ∘ v) = v :=
    funext fun i => G.fderiv_inv_fderiv hp (v i)
  rw [G.hasSign_map_iff, G.left_inv p hp, hback]
  exact ⟨rfl, rfl, h⟩

/-- Images of submanifolds agreeing on a set agree where the left inverse lands in that set. -/
theorem agreeOn_map (hM : M.carrier ⊆ G.source) (hN : N.carrier ⊆ G.source) {U : Set V}
    (h : AgreeOn U M N) : AgreeOn (G.invFun ⁻¹' U) (M.map G hM) (N.map G hN) := by
  intro q hq
  simp only [G.mem_map_iff, G.hasSign_map_iff]
  exact ⟨and_congr_right fun _ => (h _ hq).1,
    fun v a => and_congr_right fun _ => and_congr_right fun _ => (h _ hq).2 _ a⟩

/-- The product of the map with the identity of the line is smooth. -/
theorem contDiffOn_prodId :
    ContDiffOn ℝ ∞ (fun q : ℝ × V => (q.1, G.toFun q.2)) (univ ×ˢ G.source) :=
  contDiff_fst.contDiffOn.prodMk
    (G.contDiffOn_toFun.comp contDiff_snd.contDiffOn fun _ hq => hq.2)

/-- The product of the inverse with the identity of the line is smooth. -/
theorem contDiffOn_prodId_inv :
    ContDiffOn ℝ ∞ (fun q : ℝ × V' => (q.1, G.invFun q.2)) (univ ×ˢ G.target) :=
  contDiff_fst.contDiffOn.prodMk
    (G.contDiffOn_invFun.comp contDiff_snd.contDiffOn fun _ hq => hq.2)

/-- The product of a retractable map with the identity of the line. -/
@[simps]
def prodId : Retractable (ℝ × V) (ℝ × V') where
  toFun q := (q.1, G.toFun q.2)
  invFun q := (q.1, G.invFun q.2)
  source := univ ×ˢ G.source
  target := univ ×ˢ G.target
  isOpen_source := isOpen_univ.prod G.isOpen_source
  isOpen_target := isOpen_univ.prod G.isOpen_target
  contDiffOn_toFun := G.contDiffOn_prodId
  contDiffOn_invFun := G.contDiffOn_prodId_inv
  map_source q hq := ⟨trivial, G.map_source _ hq.2⟩
  left_inv q hq := by simp [G.left_inv _ hq.2]

/-- The differential of the product with the identity of the line. -/
theorem fderiv_prodId {q : ℝ × V} (hq : q.2 ∈ G.source) (w : ℝ × V) :
    fderiv ℝ G.prodId.toFun q w = (w.1, fderiv ℝ G.toFun q.2 w.2) :=
  DFunLike.congr_fun
    (hasFDerivAt_fst.prodMk ((G.hasFDerivAt hq).comp q hasFDerivAt_snd)).fderiv w

/-- Taking images commutes with cylinders. -/
theorem map_cylinder (hM : M.carrier ⊆ G.source) :
    (M.map G hM).cylinder = M.cylinder.map G.prodId (prod_mono subset_rfl hM) := by
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · constructor
    · rintro ⟨-, x, hx, hxq⟩
      exact ⟨(q.1, x), ⟨trivial, hx⟩, Prod.ext rfl hxq⟩
    · rintro ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
      exact ⟨trivial, x, hx, rfl⟩
  · obtain ⟨x, hx, hxq⟩ := hq.2
    obtain ⟨v, a, hv⟩ := M.exists_hasSign hx
    refine ⟨cylinderFrame (fderiv ℝ G.toFun x ∘ v), a, ?_, ?_⟩
    · exact (M.map G hM).hasSign_cylinderFrame (hxq ▸ G.hasSign_map_apply hM hv) q.1
    · have hs := G.prodId.hasSign_map_apply (prod_mono subset_rfl hM)
        (M.hasSign_cylinderFrame hv q.1)
      have hf : cylinderFrame (fderiv ℝ G.toFun x ∘ v) =
          fderiv ℝ G.prodId.toFun (q.1, x) ∘ cylinderFrame v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          rw [Function.comp_apply, G.fderiv_prodId (show (q.1, x).2 ∈ G.source from hM hx)] <;>
          simp [cylinderFrame]
      rw [hf, show q = G.prodId.toFun (q.1, x) from Prod.ext rfl hxq.symm]
      exact hs

/-- Taking images commutes with translations along the line. -/
theorem map_translate {A : SignedSubmanifold ε d (ℝ × V)} (c : ℝ)
    (hA : A.carrier ⊆ G.prodId.source) (hA' : (A.translate c).carrier ⊆ G.prodId.source) :
    (A.map G.prodId hA).translate c = (A.translate c).map G.prodId hA' := by
  refine eq_of_agreeOn_univ fun q _ => ?_
  have hinv : ∀ t : ℝ, G.prodId.invFun (t, q.2) = (t, G.invFun q.2) := fun _ => rfl
  have hfun : ∀ t : ℝ, G.prodId.toFun (t, G.invFun q.2) = (t, q.2) ↔
      G.toFun (G.invFun q.2) = q.2 := fun t => by simp
  refine ⟨?_, fun v a => ?_⟩
  · rw [mem_translate, mem_map_iff, mem_map_iff, mem_translate, ← Prod.mk.eta (p := q),
      hinv, hinv, hfun, hfun]
  · rw [hasSign_translate, hasSign_map_iff, hasSign_map_iff, hasSign_translate,
      ← Prod.mk.eta (p := q), hinv, hinv, hfun, hfun]
    refine and_congr_right fun hq => ?_
    have hback : fderiv ℝ G.prodId.invFun (q.1 - c, q.2) = fderiv ℝ G.prodId.invFun (q.1, q.2) := by
      have he : (fun x : ℝ × V' => G.prodId.invFun (x - (c, 0))) =
          fun x => G.prodId.invFun x - (c, 0) := by
        funext x
        simp
      have h1 := fderiv_comp_sub (𝕜 := ℝ) (f := G.prodId.invFun) (x := (q.1, q.2)) (c, (0 : V'))
      rw [he, fderiv_sub_const] at h1
      simpa [show (q.1, q.2) - (c, (0 : V')) = (q.1 - c, q.2) from
        Prod.ext rfl (sub_zero _)] using h1.symm
    have hto : fderiv ℝ G.prodId.toFun (q.1 - c, G.invFun q.2) =
        fderiv ℝ G.prodId.toFun (q.1, G.invFun q.2) := by
      have he : (fun x : ℝ × V => G.prodId.toFun (x - (c, 0))) =
          fun x => G.prodId.toFun x - (c, 0) := by
        funext x
        simp
      have h1 := fderiv_comp_sub (𝕜 := ℝ) (f := G.prodId.toFun) (x := (q.1, G.invFun q.2))
        (c, (0 : V))
      rw [he, fderiv_sub_const] at h1
      simpa [Prod.mk_sub_mk] using h1.symm
    rw [hback, hto]

/-- Taking images commutes with diffeomorphisms of the plane. -/
theorem map_transport_planeProd {A : SignedSubmanifold ε d (ℝ × (ℝ × V))}
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : ContDiff ℝ ∞ θ) (h' : ContDiff ℝ ∞ θ.symm)
    (hA : A.carrier ⊆ G.prodId.prodId.source)
    (hA' : (A.transport (planeProd V θ) (contDiff_planeProd h)
      (contDiff_planeProd_symm h')).carrier ⊆ G.prodId.prodId.source) :
    (A.map G.prodId.prodId hA).transport (planeProd V' θ) (contDiff_planeProd h)
        (contDiff_planeProd_symm h') =
      (A.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h')).map
        G.prodId.prodId hA' := by
  have hcomm : ∀ x : ℝ × (ℝ × V), (planeProd V' θ.symm) (G.prodId.prodId.toFun x) =
      G.prodId.prodId.toFun (planeProd V θ.symm x) := fun _ => rfl
  have hG : ∀ x : ℝ × (ℝ × V), x ∈ G.prodId.prodId.source → ∀ w : ℝ × (ℝ × V),
      fderiv ℝ G.prodId.prodId.toFun x w = (w.1, (w.2.1, fderiv ℝ G.toFun x.2.2 w.2.2)) :=
    fun x hx w => by rw [G.prodId.fderiv_prodId hx.2, G.fderiv_prodId hx.2.2]
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · constructor
    · intro hq
      obtain ⟨x, hx, hxq⟩ := (mem_transport _ _ _ _ q).1 hq
      refine ⟨planeProd V θ x, (mem_transport _ _ _ _ _).2 (by simpa using hx), ?_⟩
      exact (planeProd V' θ).symm.injective ((hcomm (planeProd V θ x)).trans
        (by rw [← planeProd_symm]; simpa using hxq))
    · rintro ⟨y, hy, rfl⟩
      exact (mem_transport _ _ _ _ _).2 ⟨_, (mem_transport _ _ _ _ y).1 hy, (hcomm y).symm⟩
  · obtain ⟨x, hx, hxq⟩ := (mem_transport _ _ _ _ q).1 hq
    have hy : planeProd V θ x ∈ (A.transport (planeProd V θ) (contDiff_planeProd h)
        (contDiff_planeProd_symm h')).carrier := (mem_transport _ _ _ _ _).2 (by simpa using hx)
    obtain ⟨v, a, hv⟩ := exists_hasSign _ hy
    have hqy : G.prodId.prodId.toFun (planeProd V θ x) = q :=
      (planeProd V' θ).symm.injective ((hcomm (planeProd V θ x)).trans
        (by rw [← planeProd_symm]; simpa using hxq))
    refine ⟨_, a, ?_, hqy ▸ G.prodId.prodId.hasSign_map_apply hA' hv⟩
    have hv' := (hasSign_transport _ _ _ _ _ _ _).1 hv
    rw [planeProd_symm] at hv'
    rw [hasSign_transport, planeProd_symm, ← hqy, hcomm]
    refine (congrArg (fun w => (A.map G.prodId.prodId hA).HasSign
      (G.prodId.prodId.toFun (planeProd V θ.symm (planeProd V θ x))) w a) ?_).mpr
      (G.prodId.prodId.hasSign_map_apply hA hv')
    funext i
    simp only [Function.comp_apply]
    rw [fderiv_planeProd h', hG _ (hA' hy), hG _ (hA (A.isTangentFrame hv').1),
      fderiv_planeProd h']
    rfl

end Retractable

namespace Tagging

variable (T : Tagging V V') {M M' N N' : SignedSubmanifold ε d V}

/-- The first tag is defined on every submanifold. -/
theorem subset_left (M : SignedSubmanifold ε d V) : M.carrier ⊆ T.left.source :=
  T.source_left.symm ▸ subset_univ _

/-- The second tag is defined on every submanifold. -/
theorem subset_right (M : SignedSubmanifold ε d V) : M.carrier ⊆ T.right.source :=
  T.source_right.symm ▸ subset_univ _

/-- First copies lie in the target of the first tag. -/
theorem mem_target_left {M : SignedSubmanifold ε d V} {q : V'}
    (hq : q ∈ (M.map T.left (T.subset_left M)).carrier) : q ∈ T.left.target := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact T.left.map_source x (T.subset_left M hx)

/-- Second copies lie in the target of the second tag. -/
theorem mem_target_right {M : SignedSubmanifold ε d V} {q : V'}
    (hq : q ∈ (M.map T.right (T.subset_right M)).carrier) : q ∈ T.right.target := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact T.right.map_source x (T.subset_right M hx)

/-- The disjoint union of two signed submanifolds: the union of their tagged copies. -/
def union (M N : SignedSubmanifold ε d V) : SignedSubmanifold ε d V' :=
  ofLocal ((M.map T.left (T.subset_left M)).carrier ∪ (N.map T.right (T.subset_right N)).carrier)
    (fun q w a => (M.map T.left (T.subset_left M)).HasSign q w a ∨
      (N.map T.right (T.subset_right N)).HasSign q w a)
    (fun {_ _ _} h => h.imp (fun h => ((M.map _ _).isTangentFrame h).1)
      (fun h => ((N.map _ _).isTangentFrame h).1))
    (by
      rintro p (hp | hp)
      · refine ⟨M.map T.left (T.subset_left M), ?_⟩
        filter_upwards [T.left.isOpen_target.mem_nhds (T.mem_target_left hp)] with q hq
        have hn : q ∉ (N.map T.right (T.subset_right N)).carrier := fun h =>
          disjoint_left.1 T.disjoint hq (T.mem_target_right h)
        exact ⟨or_iff_left hn, fun v a => or_iff_left fun h => hn ((N.map _ _).isTangentFrame h).1⟩
      · refine ⟨N.map T.right (T.subset_right N), ?_⟩
        filter_upwards [T.right.isOpen_target.mem_nhds (T.mem_target_right hp)] with q hq
        have hn : q ∉ (M.map T.left (T.subset_left M)).carrier := fun h =>
          disjoint_left.1 T.disjoint (T.mem_target_left h) hq
        exact ⟨or_iff_right hn,
          fun v a => or_iff_right fun h => hn ((M.map _ _).isTangentFrame h).1⟩)

/-- The points of a union are those of the two copies. -/
theorem mem_union {q : V'} : q ∈ (T.union M N).carrier ↔
    q ∈ (M.map T.left (T.subset_left M)).carrier ∨
      q ∈ (N.map T.right (T.subset_right N)).carrier :=
  Iff.rfl

/-- The signed frames of a union are those of the two copies. -/
theorem hasSign_union {q : V'} {w : Fin d → V'} {a : ε} : (T.union M N).HasSign q w a ↔
    (M.map T.left (T.subset_left M)).HasSign q w a ∨
      (N.map T.right (T.subset_right N)).HasSign q w a :=
  Iff.rfl

/-- On the target of the first tag a union is the first copy. -/
theorem agreeOn_union_left (M N : SignedSubmanifold ε d V) :
    AgreeOn T.left.target (T.union M N) (M.map T.left (T.subset_left M)) := by
  intro q hq
  have hn : q ∉ (N.map T.right (T.subset_right N)).carrier := fun h =>
    disjoint_left.1 T.disjoint hq (T.mem_target_right h)
  exact ⟨or_iff_left hn, fun v a => or_iff_left fun h => hn ((N.map _ _).isTangentFrame h).1⟩

/-- On the target of the second tag a union is the second copy. -/
theorem agreeOn_union_right (M N : SignedSubmanifold ε d V) :
    AgreeOn T.right.target (T.union M N) (N.map T.right (T.subset_right N)) := by
  intro q hq
  have hn : q ∉ (M.map T.left (T.subset_left M)).carrier := fun h =>
    disjoint_left.1 T.disjoint (T.mem_target_left h) hq
  exact ⟨or_iff_right hn, fun v a => or_iff_right fun h => hn ((M.map _ _).isTangentFrame h).1⟩

/-- A submanifold with no points outside the two targets is a union as soon as it is one on
each of them. -/
theorem eq_union {P : SignedSubmanifold ε d V'}
    (hP : P.carrier ⊆ T.left.target ∪ T.right.target)
    (hl : AgreeOn T.left.target P (M.map T.left (T.subset_left M)))
    (hr : AgreeOn T.right.target P (N.map T.right (T.subset_right N))) : P = T.union M N := by
  refine eq_of_agreeOn_univ fun q _ => ?_
  by_cases h₁ : q ∈ T.left.target
  · exact (hl.trans (T.agreeOn_union_left M N).symm) q h₁
  by_cases h₂ : q ∈ T.right.target
  · exact (hr.trans (T.agreeOn_union_right M N).symm) q h₂
  have hq : q ∉ P.carrier := fun h => (hP h).elim h₁ h₂
  have hq' : q ∉ (T.union M N).carrier := fun h =>
    h.elim (fun h => h₁ (T.mem_target_left h)) fun h => h₂ (T.mem_target_right h)
  exact ⟨iff_of_false hq hq', fun v a => iff_of_false (fun h => hq (P.isTangentFrame h).1)
    fun h => hq' ((T.union M N).isTangentFrame h).1⟩

/-- Unions of submanifolds agreeing on sets agree over the preimages of those sets. -/
theorem agreeOn_union {U U' : Set V} (hM : AgreeOn U M M') (hN : AgreeOn U' N N') :
    AgreeOn (T.left.invFun ⁻¹' U ∩ T.right.invFun ⁻¹' U') (T.union M N) (T.union M' N') := by
  intro q hq
  have h₁ := T.left.agreeOn_map (T.subset_left M) (T.subset_left M') hM q hq.1
  have h₂ := T.right.agreeOn_map (T.subset_right N) (T.subset_right N') hN q hq.2
  exact ⟨or_congr h₁.1 h₂.1, fun v a => or_congr (h₁.2 v a) (h₂.2 v a)⟩

/-- The part of a union in a set consists of the tagged parts of the summands. -/
theorem carrier_union_inter (M N : SignedSubmanifold ε d V) (C : Set V') :
    (T.union M N).carrier ∩ C = T.left.toFun '' (M.carrier ∩ T.left.toFun ⁻¹' C) ∪
      T.right.toFun '' (N.carrier ∩ T.right.toFun ⁻¹' C) := by
  rw [image_inter_preimage, image_inter_preimage, ← union_inter_distrib_right]
  rfl

/-- A union is compact in a set over which both summands are compact. -/
theorem isCompact_union_inter {C : Set V'} (hM : IsCompact (M.carrier ∩ T.left.toFun ⁻¹' C))
    (hN : IsCompact (N.carrier ∩ T.right.toFun ⁻¹' C)) :
    IsCompact ((T.union M N).carrier ∩ C) := by
  rw [T.carrier_union_inter]
  exact (hM.image_of_continuousOn (T.left.contDiffOn_toFun.continuousOn.mono
    (inter_subset_left.trans (T.subset_left M)))).union
      (hN.image_of_continuousOn (T.right.contDiffOn_toFun.continuousOn.mono
        (inter_subset_left.trans (T.subset_right N))))

/-- The tagging of `ℝ × V` in `ℝ × V'` which leaves the line alone. -/
def prodId : Tagging (ℝ × V) (ℝ × V') where
  left := T.left.prodId
  right := T.right.prodId
  source_left := by simp [T.source_left]
  source_right := by simp [T.source_right]
  disjoint := T.disjoint.set_prod_right univ univ

/-- Cylinders commute with unions. -/
theorem cylinder_union (M N : SignedSubmanifold ε d V) :
    (T.union M N).cylinder = T.prodId.union M.cylinder N.cylinder := by
  refine T.prodId.eq_union ?_ ?_ ?_
  · rintro q ⟨-, hq | hq⟩
    exacts [Or.inl ⟨trivial, T.mem_target_left hq⟩, Or.inr ⟨trivial, T.mem_target_right hq⟩]
  · refine ((T.agreeOn_union_left M N).cylinder T.left.isOpen_target).trans ?_
    rw [Retractable.map_cylinder]
    exact .refl _ _
  · refine ((T.agreeOn_union_right M N).cylinder T.right.isOpen_target).trans ?_
    rw [Retractable.map_cylinder]
    exact .refl _ _

/-- Translations along the line commute with unions. -/
theorem translate_union (A B : SignedSubmanifold ε d (ℝ × V)) (c : ℝ) :
    (T.prodId.union A B).translate c = T.prodId.union (A.translate c) (B.translate c) := by
  refine T.prodId.eq_union ?_ ?_ ?_
  · intro q hq
    rcases (mem_translate _ c q).1 hq with h | h
    exacts [Or.inl ⟨trivial, (T.prodId.mem_target_left h).2⟩,
      Or.inr ⟨trivial, (T.prodId.mem_target_right h).2⟩]
  · refine (((T.prodId.agreeOn_union_left A B).translate c).mono
      fun q hq => ⟨trivial, hq.2⟩).trans ?_
    have e : (A.map T.prodId.left (T.prodId.subset_left A)).translate c =
        (A.translate c).map T.prodId.left (T.prodId.subset_left _) :=
      T.left.map_translate c _ _
    rw [e]
    exact .refl _ _
  · refine (((T.prodId.agreeOn_union_right A B).translate c).mono
      fun q hq => ⟨trivial, hq.2⟩).trans ?_
    have e : (B.map T.prodId.right (T.prodId.subset_right B)).translate c =
        (B.translate c).map T.prodId.right (T.prodId.subset_right _) :=
      T.right.map_translate c _ _
    rw [e]
    exact .refl _ _

/-- Diffeomorphisms of the plane commute with unions. -/
theorem transport_planeProd_union (A B : SignedSubmanifold ε d (ℝ × (ℝ × V)))
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : ContDiff ℝ ∞ θ) (h' : ContDiff ℝ ∞ θ.symm) :
    (T.prodId.prodId.union A B).transport (planeProd V' θ) (contDiff_planeProd h)
        (contDiff_planeProd_symm h') =
      T.prodId.prodId.union
        (A.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h'))
        (B.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h')) := by
  refine T.prodId.prodId.eq_union ?_ ?_ ?_
  · intro q hq
    rcases (mem_transport _ _ _ _ q).1 hq with h | h
    exacts [Or.inl ⟨trivial, trivial, (T.prodId.prodId.mem_target_left h).2.2⟩,
      Or.inr ⟨trivial, trivial, (T.prodId.prodId.mem_target_right h).2.2⟩]
  · refine (((T.prodId.prodId.agreeOn_union_left A B).transport (planeProd V' θ)
      (contDiff_planeProd h) (contDiff_planeProd_symm h')).mono
        fun q hq => ⟨trivial, trivial, hq.2.2⟩).trans ?_
    have e : (A.map T.prodId.prodId.left (T.prodId.prodId.subset_left A)).transport
        (planeProd V' θ) (contDiff_planeProd h) (contDiff_planeProd_symm h') =
        (A.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h')).map
          T.prodId.prodId.left (T.prodId.prodId.subset_left _) :=
      T.left.map_transport_planeProd h h' _ _
    rw [e]
    exact .refl _ _
  · refine (((T.prodId.prodId.agreeOn_union_right A B).transport (planeProd V' θ)
      (contDiff_planeProd h) (contDiff_planeProd_symm h')).mono
        fun q hq => ⟨trivial, trivial, hq.2.2⟩).trans ?_
    have e : (B.map T.prodId.prodId.right (T.prodId.prodId.subset_right B)).transport
        (planeProd V' θ) (contDiff_planeProd h) (contDiff_planeProd_symm h') =
        (B.transport (planeProd V θ) (contDiff_planeProd h) (contDiff_planeProd_symm h')).map
          T.prodId.prodId.right (T.prodId.prodId.subset_right _) :=
      T.right.map_transport_planeProd h h' _ _
    rw [e]
    exact .refl _ _

/-- The union of two maps, each acting on its own tagged copy. -/
def unionMap (f g : V → V) (q : V') : V' :=
  open scoped Classical in
  if q ∈ T.left.target then T.left.toFun (f (T.left.invFun q))
  else T.right.toFun (g (T.right.invFun q))

/-- The union of two maps on the first copy. -/
theorem unionMap_left (f g : V → V) (x : V) :
    T.unionMap f g (T.left.toFun x) = T.left.toFun (f x) := by
  have hx : x ∈ T.left.source := T.source_left.symm ▸ trivial
  simp [unionMap, T.left.map_source x hx, T.left.left_inv x hx]

/-- The union of two maps on the second copy. -/
theorem unionMap_right (f g : V → V) (x : V) :
    T.unionMap f g (T.right.toFun x) = T.right.toFun (g x) := by
  have hx : x ∈ T.right.source := T.source_right.symm ▸ trivial
  simp [unionMap, disjoint_right.1 T.disjoint (T.right.map_source x hx), T.right.left_inv x hx]

/-- The union of two signed maps is a signed map. -/
theorem isSignedMap_unionMap {f g : V → V} (hf : IsSignedMap f M M') (hg : IsSignedMap g N N') :
    IsSignedMap (T.unionMap f g) (T.union M N) (T.union M' N') := by
  refine .of_local ?_ ?_
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [T.unionMap_left]
      exact Or.inl ⟨_, hf.1 hx, rfl⟩
    · rw [T.unionMap_right]
      exact Or.inr ⟨_, hg.1 hx, rfl⟩
  · rintro p (hp | hp)
    · refine ⟨M.map T.left (T.subset_left M), M'.map T.left (T.subset_left M'),
        T.left.toFun ∘ f ∘ T.left.invFun, ((isSignedMap_map _ _).comp hf).comp
          (isSignedMap_map_inv _ _), ?_, fun v a h => Or.inl h⟩
      filter_upwards [T.left.isOpen_target.mem_nhds (T.mem_target_left hp)] with q hq
      exact ⟨(T.agreeOn_union_left M N q hq).1, (T.agreeOn_union_left M N q hq).2,
        fun _ => if_pos hq⟩
    · refine ⟨N.map T.right (T.subset_right N), N'.map T.right (T.subset_right N'),
        T.right.toFun ∘ g ∘ T.right.invFun, ((isSignedMap_map _ _).comp hg).comp
          (isSignedMap_map_inv _ _), ?_, fun v a h => Or.inr h⟩
      filter_upwards [T.right.isOpen_target.mem_nhds (T.mem_target_right hp)] with q hq
      exact ⟨(T.agreeOn_union_right M N q hq).1, (T.agreeOn_union_right M N q hq).2,
        fun _ => if_neg (disjoint_right.1 T.disjoint hq)⟩

/-- Relative diffeomorphisms of the summands give one of the union. -/
theorem isDiffeomorphicRel_union {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : Tagging W W} {M M' N N' : SignedSubmanifold ε d W} {F F' : Set W}
    (hF : ∀ q ∈ F', T.left.invFun q ∈ F ∧ T.right.invFun q ∈ F)
    (hM : IsDiffeomorphicRel F M M') (hN : IsDiffeomorphicRel F N N') :
    IsDiffeomorphicRel F' (T.union M N) (T.union M' N') := by
  obtain ⟨f, f', hf, hf', hff, hff', hfF, hfF'⟩ := hM
  obtain ⟨g, g', hg, hg', hgg, hgg', hgF, hgF'⟩ := hN
  refine ⟨_, _, T.isSignedMap_unionMap hf hg, T.isSignedMap_unionMap hf' hg', ?_, ?_, ?_, ?_⟩
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [T.unionMap_left, hff hx]
    · simp [T.unionMap_right, hgg hx]
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simp [T.unionMap_left, hff' hx]
    · simp [T.unionMap_right, hgg' hx]
  · rintro q ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hq⟩
    · have := (hF _ hq).1
      rw [T.left.left_inv x (T.subset_left M hx)] at this
      simp [T.unionMap_left, hfF ⟨hx, this⟩]
    · have := (hF _ hq).2
      rw [T.right.left_inv x (T.subset_right N hx)] at this
      simp [T.unionMap_right, hgF ⟨hx, this⟩]
  · rintro q ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hq⟩
    · have := (hF _ hq).1
      rw [T.left.left_inv x (T.subset_left M' hx)] at this
      simp [T.unionMap_left, hfF' ⟨hx, this⟩]
    · have := (hF _ hq).2
      rw [T.right.left_inv x (T.subset_right N' hx)] at this
      simp [T.unionMap_right, hgF' ⟨hx, this⟩]

end Tagging

end Canon.SignedSubmanifold
