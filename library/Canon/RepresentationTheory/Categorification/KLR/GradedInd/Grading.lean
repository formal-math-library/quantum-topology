import Canon.RepresentationTheory.Categorification.KLR.GradedInd.Defs
import Canon.RepresentationTheory.Categorification.KLR.HullGrading

noncomputable section

open CategoryTheory QuiverHecke TensorProduct

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

section Parts

variable {m : ℕ}

/-- A generator lies in the part of its degree.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem gen_mem_klrGradedPart (g : Gen I m) :
    (Hull.gen _ m ∅ g : G.KlrHull k m) ∈ G.klrGradedPart k m (G.klrDegree g) :=
  Submodule.subset_span ⟨[g], by rw [List.map_singleton, List.sum_singleton],
    by rw [List.map_singleton, List.prod_singleton]⟩

/-- `1` lies in degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem one_mem_klrGradedPart : (1 : G.KlrHull k m) ∈ G.klrGradedPart k m 0 :=
  Submodule.subset_span ⟨[], rfl, by rw [List.map_nil, List.prod_nil]⟩

/-- `R_e R_{e'} ⊆ R_{e+e'}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem mul_mem_klrGradedPart {e e' : ℤ} {a b : G.KlrHull k m}
    (ha : a ∈ G.klrGradedPart k m e) (hb : b ∈ G.klrGradedPart k m e') :
    a * b ∈ G.klrGradedPart k m (e + e') := by
  have hle : G.klrGradedPart k m e * G.klrGradedPart k m e' ≤ G.klrGradedPart k m (e + e') := by
    unfold klrGradedPart
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, ⟨l, hl, rfl⟩, y, ⟨l', hl', rfl⟩, rfl⟩
    exact ⟨l ++ l', by rw [List.map_append, List.sum_append, hl, hl'],
      by rw [List.map_append, List.prod_append]⟩
  exact hle (Submodule.mul_mem_mul ha hb)

/-- Scalars lie in degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem algebraMap_mem_klrGradedPart (c : k) :
    algebraMap k (G.KlrHull k m) c ∈ G.klrGradedPart k m 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c one_mem_klrGradedPart

end Parts

/-- An additive map out of an internal direct sum, prescribed on each summand by a map on the whole
space (used inside proofs only, for the degree projections).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem exists_addMonoidHom_of_isInternal {R X Y : Type*} [Semiring R] [AddCommMonoid X]
    [Module R X] [AddCommMonoid Y] {p : ℤ → Submodule R X} (hp : DirectSum.IsInternal p)
    (φ : ℤ → X →+ Y) : ∃ Φ : X →+ Y, ∀ e x, x ∈ p e → Φ x = φ e x := by
  let eX := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) hp
  refine ⟨(DirectSum.toAddMonoid fun e => (φ e).comp (p e).subtype.toAddMonoidHom).comp
    eX.symm.toLinearMap.toAddMonoidHom, fun e x hx => ?_⟩
  have hs : eX.symm x = DirectSum.of (fun i => ↥(p i)) e ⟨x, hx⟩ :=
    (LinearEquiv.symm_apply_eq eX).2 (DirectSum.coeLinearMap_of p e ⟨x, hx⟩).symm
  change DirectSum.toAddMonoid _ (eX.symm x) = _
  rw [hs, DirectSum.toAddMonoid_of]
  rfl

variable (μ : I →₀ ℕ) {ν ν' : I →₀ ℕ}

/-- The part of `R(μ) ⊗_ℤ N` of degree `d`, before the quotient: the `ℤ`-span of the `a ⊗ n`,
`a ∈ R(μ)_e`, `n ∈ N_f`, `e + f = d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
def indTensorPart (N : G.GradedKlrPairModule.{v} k ν ν') (d : ℤ) :
    Submodule ℤ (G.KlrHull k μ.degree ⊗[ℤ] N.carrier) :=
  Submodule.span ℤ {y | ∃ (e f : ℤ) (a : G.KlrHull k μ.degree) (n : N.carrier), e + f = d ∧
    a ∈ G.klrGradedPart k μ.degree e ∧ n ∈ N.grading f ∧ y = a ⊗ₜ[ℤ] n}

variable {μ}

/-- `R(μ)_c · (part d) ⊆ part (c + d)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem smul_mem_indTensorPart {N : G.GradedKlrPairModule.{v} k ν ν'} {c d : ℤ}
    {x : G.KlrHull k μ.degree} (hx : x ∈ G.klrGradedPart k μ.degree c)
    {z : G.KlrHull k μ.degree ⊗[ℤ] N.carrier} (hz : z ∈ indTensorPart μ N d) :
    x • z ∈ indTensorPart μ N (c + d) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, f, a, n, rfl, ha, hn, rfl⟩ := hy
    rw [smul_tmul', smul_eq_mul]
    exact Submodule.subset_span ⟨c + e, f, x * a, n, add_assoc c e f,
      mul_mem_klrGradedPart hx ha, hn, rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [smul_add]; exact add_mem hy hy'
  | smul r y _ hy =>
    rw [show x • (r • y) = r • (x • y) from map_zsmul (DistribSMul.toAddMonoidHom _ x) r y]
    exact Submodule.smul_mem _ r hy

/-- A projection prescribed on products of homogeneous elements acts on each part as `1` or `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem proj_indTensorPart {N : G.GradedKlrPairModule.{v} k ν ν'}
    {P : G.KlrHull k μ.degree ⊗[ℤ] N.carrier →+ G.KlrHull k μ.degree ⊗[ℤ] N.carrier} {d : ℤ}
    (hP : ∀ e f (a : G.KlrHull k μ.degree) (n : N.carrier), a ∈ G.klrGradedPart k μ.degree e →
      n ∈ N.grading f → P (a ⊗ₜ n) = if e + f = d then a ⊗ₜ n else 0)
    {d' : ℤ} {y : G.KlrHull k μ.degree ⊗[ℤ] N.carrier} (hy : y ∈ indTensorPart μ N d') :
    P y = if d' = d then y else 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, f, a, n, rfl, ha, hn, rfl⟩ := hx
    exact hP e f a n ha hn
  | zero => rw [map_zero, ite_self]
  | add x x' _ _ hx hx' =>
    rw [map_add, hx, hx']
    split_ifs
    · rfl
    · exact add_zero 0
  | smul r x _ hx =>
    rw [map_zsmul, hx]
    split_ifs
    · rfl
    · exact smul_zero r

namespace KlrParabolicInclusion

variable {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

/-- `ι(g ⊗ 1)` has the degree of `g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_gen_tmul_one_mem (g : Gen I ν.degree) :
    ι.toHom ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ 1) ∈
      G.klrGradedPart k μ.degree (G.klrDegree g) := by
  classical
  rw [toHom_gen_tmul_one]
  split_ifs
  · refine Submodule.sum_mem _ fun j _ => ?_
    have hm := gen_mem_klrGradedPart (G := G) (k := k)
      (g.sideLeft (show ν.degree + ν'.degree = μ.degree by rw [← h, map_add]) j)
    rwa [klrDegree_sideLeft] at hm
  · exact zero_mem _

/-- `ι(1 ⊗ g)` has the degree of `g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_one_tmul_gen_mem (g : Gen I ν'.degree) :
    ι.toHom ((1 : G.KlrHull k ν.degree) ⊗ₜ (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) ∈
      G.klrGradedPart k μ.degree (G.klrDegree g) := by
  classical
  rw [toHom_one_tmul_gen]
  split_ifs
  · refine Submodule.sum_mem _ fun i _ => ?_
    have hm := gen_mem_klrGradedPart (G := G) (k := k)
      (g.sideRight (show ν.degree + ν'.degree = μ.degree by rw [← h, map_add]) i)
    rwa [klrDegree_sideRight] at hm
  · exact zero_mem _

/-- `ι(1)` has degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_one_mem : ι.toHom 1 ∈ G.klrGradedPart k μ.degree 0 := by
  rw [toHom_one]
  exact Submodule.sum_mem _ fun i _ => ι.toHom_gen_tmul_one_mem (.idem i)

variable (N : G.GradedKlrPairModule.{v} k ν ν')

/-- The balancing relation `a ι(b) ⊗ n - a ⊗ b n` lies in `inducedRelations`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem rel_mem (a : G.KlrHull k μ.degree) (b : G.KlrPairHull k ν ν') (n : N.carrier) :
    (a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n) ∈
      NonUnitalRingHom.inducedRelations ι.ringHom N.carrier :=
  Submodule.subset_span ⟨a, b, n, rfl⟩

variable {N}
variable {P : G.KlrHull k μ.degree ⊗[ℤ] N.carrier →+ G.KlrHull k μ.degree ⊗[ℤ] N.carrier}
  {d : ℤ}
  (hP : ∀ e f (a : G.KlrHull k μ.degree) (n : N.carrier), a ∈ G.klrGradedPart k μ.degree e →
    n ∈ N.grading f → P (a ⊗ₜ n) = if e + f = d then a ⊗ₜ n else 0)
  (hAtop : ∀ a : G.KlrHull k μ.degree, a ∈ ⨆ e, G.klrGradedPart k μ.degree e)
  (hNtop : ∀ n : N.carrier, n ∈ ⨆ f, N.grading f)

include hP hAtop hNtop in
/-- For `b` acting with one degree `c` on both sides, `P` keeps every relation
`a ι(b) ⊗ n - a ⊗ bn`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem proj_rel_of_homogeneous (b : G.KlrPairHull k ν ν') (c : ℤ)
    (hbA : ∀ e a, a ∈ G.klrGradedPart k μ.degree e →
      a * ι.toHom b ∈ G.klrGradedPart k μ.degree (e + c))
    (hbN : ∀ f (n : N.carrier), n ∈ N.grading f → b • n ∈ N.grading (f + c))
    (a : G.KlrHull k μ.degree) (n : N.carrier) :
    P ((a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n)) ∈
      NonUnitalRingHom.inducedRelations ι.ringHom N.carrier := by
  refine Submodule.iSup_induction (motive := fun a => ∀ n : N.carrier,
    P ((a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n)) ∈
      NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) _ (hAtop a) ?_ ?_ ?_ n
  · intro e a ha n
    refine Submodule.iSup_induction (motive := fun n : N.carrier =>
      P ((a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n)) ∈
        NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) _ (hNtop n) ?_ ?_ ?_
    · intro f n hn
      rw [map_sub, hP (e + c) f _ n (hbA e a ha) hn, hP e (f + c) a _ ha (hbN f n hn)]
      by_cases hd : e + c + f = d
      · rw [if_pos hd, if_pos (by omega)]
        exact ι.rel_mem N a b n
      · rw [if_neg hd, if_neg (by omega), sub_zero]
        exact zero_mem _
    · rw [smul_zero, tmul_zero, tmul_zero, sub_zero, map_zero]
      exact zero_mem _
    · intro n n' hn hn'
      rw [smul_add, tmul_add, tmul_add, add_sub_add_comm, map_add]
      exact add_mem hn hn'
  · intro n
    rw [zero_mul, zero_tmul, zero_tmul, sub_zero, map_zero]
    exact zero_mem _
  · intro a a' ha ha' n
    rw [add_mul, add_tmul, add_tmul, add_sub_add_comm, map_add]
    exact add_mem (ha n) (ha' n)

include hP hAtop hNtop in
/-- `P` keeps every relation `a ι(b) ⊗ n - a ⊗ bn`, for every `b`: `g ⊗ 1`, `1 ⊗ g` and scalars act
with one degree, and the `b` that are kept are closed under sums and products.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem proj_rel (b : G.KlrPairHull k ν ν') (a : G.KlrHull k μ.degree) (n : N.carrier) :
    P ((a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n)) ∈
      NonUnitalRingHom.inducedRelations ι.ringHom N.carrier := by
  let Q : G.KlrPairHull k ν ν' → Prop := fun b => ∀ (a : G.KlrHull k μ.degree) (n : N.carrier),
    P ((a * ι.toHom b) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] (b • n)) ∈
      NonUnitalRingHom.inducedRelations ι.ringHom N.carrier
  have hadd : ∀ b b', Q b → Q b' → Q (b + b') := fun b b' hb hb' a n => by
    rw [map_add, mul_add, add_tmul, add_smul, tmul_add, add_sub_add_comm, map_add]
    exact add_mem (hb a n) (hb' a n)
  have hmul : ∀ b b', Q b → Q b' → Q (b * b') := fun b b' hb hb' a n => by
    rw [show (a * ι.toHom (b * b')) ⊗ₜ[ℤ] n - a ⊗ₜ[ℤ] ((b * b') • n) =
      ((a * ι.toHom b) * ι.toHom b') ⊗ₜ[ℤ] n - (a * ι.toHom b) ⊗ₜ[ℤ] (b' • n) +
        ((a * ι.toHom b) ⊗ₜ[ℤ] (b' • n) - a ⊗ₜ[ℤ] (b • b' • n)) by
      rw [map_mul, mul_assoc, mul_smul, sub_add_sub_cancel], map_add]
    exact add_mem (hb' _ n) (hb a _)
  have halg : ∀ c : k, Q (algebraMap k _ c) := fun c =>
    ι.proj_rel_of_homogeneous hP hAtop hNtop _ 0 (fun e a ha => by
      rw [Algebra.algebraMap_eq_smul_one, ι.map_smul, mul_smul_comm]
      have hm := mul_mem_klrGradedPart ha ι.toHom_one_mem
      rw [add_zero] at hm ⊢
      exact Submodule.smul_mem _ c hm) fun f n hn => by
      rw [algebraMap_smul, add_zero]
      exact Submodule.smul_mem _ c hn
  have hL : ∀ x : G.KlrHull k ν.degree, Q (x ⊗ₜ 1) := fun x =>
    Hull.induction_gen (P := fun x => Q (x ⊗ₜ 1)) x
      (fun c => by rw [← Algebra.TensorProduct.algebraMap_apply]; exact halg c)
      (fun g => ι.proj_rel_of_homogeneous hP hAtop hNtop _ _
        (fun e a ha => mul_mem_klrGradedPart ha (ι.toHom_gen_tmul_one_mem g))
        fun f n hn => N.genL_smul_mem g f n hn)
      (fun x y hx hy => by rw [add_tmul]; exact hadd _ _ hx hy)
      fun x y hx hy => by
        rw [show (x * y) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree) = (x ⊗ₜ 1) * (y ⊗ₜ 1) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        exact hmul _ _ hx hy
  have hR : ∀ y : G.KlrHull k ν'.degree, Q (1 ⊗ₜ y) := fun y =>
    Hull.induction_gen (P := fun y => Q (1 ⊗ₜ y)) y
      (fun c => by rw [← Algebra.TensorProduct.algebraMap_apply']; exact halg c)
      (fun g => ι.proj_rel_of_homogeneous hP hAtop hNtop _ _
        (fun e a ha => mul_mem_klrGradedPart ha (ι.toHom_one_tmul_gen_mem g))
        fun f n hn => N.genR_smul_mem g f n hn)
      (fun x y hx hy => by rw [tmul_add]; exact hadd _ _ hx hy)
      fun x y hx hy => by
        rw [show (1 : G.KlrHull k ν.degree) ⊗ₜ[k] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        exact hmul _ _ hx hy
  induction b using TensorProduct.induction_on generalizing a n with
  | zero =>
    have h0 := halg 0
    rw [map_zero] at h0
    exact h0 a n
  | tmul x y =>
    rw [show x ⊗ₜ[k] y = (x ⊗ₜ 1) * (1 ⊗ₜ y) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact hmul _ _ (hL x) (hR y) a n
  | add b b' hb hb' => exact hadd b b' (fun a n => hb a n) (fun a n => hb' a n) a n

include hP hAtop hNtop in
/-- `P` keeps `inducedRelations`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem proj_mem_inducedRelations {x : G.KlrHull k μ.degree ⊗[ℤ] N.carrier}
    (hx : x ∈ NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) :
    P x ∈ NonUnitalRingHom.inducedRelations ι.ringHom N.carrier := by
  have key : ∀ a' : G.KlrHull k μ.degree,
      P (a' • x) ∈ NonUnitalRingHom.inducedRelations ι.ringHom N.carrier := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, n, rfl⟩ := hy
      intro a'
      rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact ι.proj_rel hP hAtop hNtop b (a' * a) n
    | zero => intro a'; rw [smul_zero, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro a'; rw [smul_add, map_add]; exact add_mem (hy a') (hz a')
    | smul a'' y _ hy => intro a'; rw [smul_smul]; exact hy (a' * a'')
  have h1 := key 1
  rwa [one_smul] at h1

end KlrParabolicInclusion

namespace KlrParabolicInclusion

variable {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
  (N : G.GradedKlrPairModule.{v} k ν ν')

attribute [local instance] indModuleK

/-- An element of `(Ind N)_d` is the class of an element of the part `d` of `R(μ) ⊗_ℤ N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem exists_of_mem_indGrading {d : ℤ} {y : ι.ind.obj ((forgetPair G k ν ν').obj N)}
    (hy : y ∈ ι.indGrading N d) : ∃ z ∈ indTensorPart μ N d,
      y = Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, f, a, n, hef, ha, hn, rfl⟩ := hx
    exact ⟨a ⊗ₜ n, Submodule.subset_span ⟨e, f, a, n, hef, ha, hn, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, (Submodule.Quotient.mk_zero _).symm⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', rfl⟩ := hx'
    exact ⟨z + z', add_mem hz hz', (Submodule.Quotient.mk_add _).symm⟩
  | smul c x _ hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    have hm := smul_mem_indTensorPart (algebraMap_mem_klrGradedPart (G := G) c) hz
    rw [zero_add] at hm
    exact ⟨_, hm, (Submodule.Quotient.mk_smul _ _ _).symm⟩

/-- The class of an element of the part `d` lies in `(Ind N)_d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem mk_mem_indGrading {d : ℤ} {z : G.KlrHull k μ.degree ⊗[ℤ] N.carrier}
    (hz : z ∈ indTensorPart μ N d) :
    (Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) z :
      ι.ind.obj ((forgetPair G k ν ν').obj N)) ∈ ι.indGrading N d := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, f, a, n, hef, ha, hn, rfl⟩ := hy
    exact Submodule.subset_span ⟨e, f, a, n, hef, ha, hn, rfl⟩
  | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [Submodule.Quotient.mk_add]; exact add_mem hy hy'
  | smul r y _ hy =>
    rw [show Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
      (r • y) = r • Submodule.Quotient.mk y from map_zsmul (Submodule.mkQ _) r y]
    exact zsmul_mem hy r

variable {ι N} in
/-- The parts of `Ind N` are independent, given degree projections `P d` on `R(μ) ⊗_ℤ N` that keep
the relations.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem indGrading_iSupIndep
    (P : ℤ → G.KlrHull k μ.degree ⊗[ℤ] N.carrier →+ G.KlrHull k μ.degree ⊗[ℤ] N.carrier)
    (hP : ∀ d e f (a : G.KlrHull k μ.degree) (n : N.carrier), a ∈ G.klrGradedPart k μ.degree e →
      n ∈ N.grading f → P d (a ⊗ₜ n) = if e + f = d then a ⊗ₜ n else 0)
    (hR : ∀ d x, x ∈ NonUnitalRingHom.inducedRelations ι.ringHom N.carrier →
      P d x ∈ NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) :
    iSupIndep (ι.indGrading N) := by
  refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun y hy hy' => ?_
  obtain ⟨z, hz, rfl⟩ := ι.exists_of_mem_indGrading N hy
  have hS : ∀ y' ∈ ⨆ (j) (_ : j ≠ d), ι.indGrading N j, ∃ z',
      y' = Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) z' ∧
        P d z' = 0 := by
    intro y' hy'
    refine Submodule.iSup_induction
      (motive := fun y' : ι.ind.obj ((forgetPair G k ν ν').obj N) => ∃ z',
      y' =Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) z' ∧
        P d z' = 0) _ hy' ?_ ?_ ?_
    · intro j y'' hy''
      by_cases hj : j = d
      · subst hj
        rw [iSup_neg (fun h => h rfl), Submodule.mem_bot] at hy''
        exact ⟨0, hy''.trans (Submodule.Quotient.mk_zero _).symm, map_zero _⟩
      · rw [iSup_pos hj] at hy''
        obtain ⟨z', hz', rfl⟩ := ι.exists_of_mem_indGrading N hy''
        exact ⟨z', rfl, by rw [proj_indTensorPart (hP d) hz', if_neg hj]⟩
    · exact ⟨0, (Submodule.Quotient.mk_zero _).symm, map_zero _⟩
    · rintro _ _ ⟨z1, rfl, h1⟩ ⟨z2, rfl, h2⟩
      exact ⟨z1 + z2, (Submodule.Quotient.mk_add _).symm, by rw [map_add, h1, h2, add_zero]⟩
  obtain ⟨z', hzz, hz'⟩ := hS _ hy'
  have hmem := hR d _ ((Submodule.Quotient.eq _).1 hzz)
  rw [map_sub, hz', sub_zero, proj_indTensorPart (hP d) hz, if_pos rfl] at hmem
  exact (Submodule.Quotient.mk_eq_zero _).2 hmem

variable {ι N} in
/-- The parts of `Ind N` span: those of `R(μ)` and of `N` do.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem indGrading_iSup_eq_top
    (hAtop : ∀ a : G.KlrHull k μ.degree, a ∈ ⨆ e, G.klrGradedPart k μ.degree e)
    (hNtop : ∀ n : N.carrier, n ∈ ⨆ f, N.grading f) : ⨆ d, ι.indGrading N d = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective (NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) y
  induction z using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
  | tmul a n =>
    refine Submodule.iSup_induction (motive := fun a => (Submodule.Quotient.mk
      (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) (a ⊗ₜ[ℤ] n) :
        ι.ind.obj ((forgetPair G k ν ν').obj N)) ∈ ⨆ d, ι.indGrading N d) _ (hAtop a) ?_ ?_ ?_
    · intro e a ha
      refine Submodule.iSup_induction (motive := fun n => (Submodule.Quotient.mk
        (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier) (a ⊗ₜ[ℤ] n) :
          ι.ind.obj ((forgetPair G k ν ν').obj N)) ∈ ⨆ d, ι.indGrading N d) _ (hNtop n) ?_ ?_ ?_
      · intro f n hn
        have hm := ι.mk_mem_indGrading N (Submodule.subset_span ⟨e, f, a, n, rfl, ha, hn, rfl⟩)
        exact le_iSup (ι.indGrading N) (e + f) hm
      · rw [tmul_zero, Submodule.Quotient.mk_zero]; exact zero_mem _
      · intro n n' hn hn'
        rw [tmul_add, Submodule.Quotient.mk_add]
        exact add_mem hn hn'
    · rw [zero_tmul, Submodule.Quotient.mk_zero]; exact zero_mem _
    · intro a a' ha ha'
      rw [add_tmul, Submodule.Quotient.mk_add]
      exact add_mem ha ha'
  | add z z' hz hz' => rw [Submodule.Quotient.mk_add]; exact add_mem hz hz'

/-- The pinned grading of `Ind N` is internal, given that the hull `R(μ)` is graded.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem indGrading_isInternal_of (hA : DirectSum.IsInternal (G.klrGradedPart k μ.degree)) :
    DirectSum.IsInternal (ι.indGrading N) := by
  have hAtop : ∀ a : G.KlrHull k μ.degree, a ∈ ⨆ e, G.klrGradedPart k μ.degree e := fun a =>
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hA).2 ▸ Submodule.mem_top
  have hNtop : ∀ n : N.carrier, n ∈ ⨆ f, N.grading f := fun n =>
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal).2 ▸
      Submodule.mem_top
  choose pN hpN using fun j : ℤ => exists_addMonoidHom_of_isInternal N.isInternal
    fun e => if e = j then AddMonoidHom.id N.carrier else 0
  let φ : ℤ → ℤ → G.KlrHull k μ.degree →+ N.carrier →+ G.KlrHull k μ.degree ⊗[ℤ] N.carrier :=
    fun d e => AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun n => a ⊗ₜ[ℤ] pN (d - e) n)
      fun n n' => by rw [map_add, tmul_add]) fun a a' => AddMonoidHom.ext fun n => add_tmul a a' _
  choose β hβ using fun d : ℤ => exists_addMonoidHom_of_isInternal hA (φ d)
  have hPex : ∀ d : ℤ, ∃ P : G.KlrHull k μ.degree ⊗[ℤ] N.carrier →+
      G.KlrHull k μ.degree ⊗[ℤ] N.carrier, ∀ e f (a : G.KlrHull k μ.degree) (n : N.carrier),
        a ∈ G.klrGradedPart k μ.degree e → n ∈ N.grading f →
          P (a ⊗ₜ n) = if e + f = d then a ⊗ₜ n else 0 := fun d =>
    ⟨liftAddHom (β d) fun r m n =>
      (DFunLike.congr_fun (map_zsmul (β d) r m) n).trans (map_zsmul (β d m) r n).symm,
      fun e f a n ha hn => by
        change β d a n = _
        rw [hβ d e a ha]
        change a ⊗ₜ[ℤ] pN (d - e) n = _
        rw [hpN (d - e) f n hn]
        by_cases hd : e + f = d
        · rw [if_pos hd, if_pos (by omega), AddMonoidHom.id_apply]
        · rw [if_neg hd, if_neg (by omega), AddMonoidHom.zero_apply, tmul_zero]⟩
  choose P hP using hPex
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨indGrading_iSupIndep P hP (fun d _ hx => ι.proj_mem_inducedRelations (hP d) hAtop hNtop hx),
      indGrading_iSup_eq_top hAtop hNtop⟩

end KlrParabolicInclusion

variable (G k) in
/-- `IndGradingInternal`, given `HullGraded` (a hypothesis here; proved in
`KLR.GradedInd` from `hullGraded`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
theorem indGradingInternal_of_hullGraded (hA : G.HullGraded k) : G.IndGradingInternal.{v} k :=
  fun _ _ μ _ ι N => ι.indGrading_isInternal_of N (hA μ.degree)

end SimpleGraph
