/-
Tests for the vector bundle associated to a representation.
-/
import Canon.Lemmas.VectorBundle.HalfLineBundle
import Canon.Topology.VectorBundle.AssociatedRep.Widening.FurtherChecks
import Mathlib.Topology.Algebra.Group.Matrix

open Bundle Set MulOpposite PrincipalBundle
open scoped Matrix

noncomputable section

namespace Bundle.AssociatedRep

/-- An invertible matrix `g`, read as an automorphism of `ℝⁿ` through `FrameBundle.toGL`, acts by
`g *ᵥ ·`. -/
theorem toGL_symm_apply {n : ℕ} (g : GL (Fin n) ℝ) (w : Fin n → ℝ) :
    (FrameBundle.toGL n).symm g w = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := by
  conv_rhs => rw [← MulEquiv.apply_symm_apply (FrameBundle.toGL n) g, FrameBundle.coe_toGL,
    ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  all_goals rfl

/-- `g`, read as an automorphism of `ℝⁿ`, undoes the matrix action of `g⁻¹`. -/
theorem toGL_symm_mulVec_inv {n : ℕ} (g : GL (Fin n) ℝ) (w : Fin n → ℝ) :
    (FrameBundle.toGL n).symm g (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) = w := by
  rw [toGL_symm_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mulVec]

variable {B : Type*} [TopologicalSpace B] {n k : ℕ} (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = n) (ρ : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ)

/-- The point `[p, v]` of the fibre of `F(E) ×_ρ ℝᵏ` over `π p`. -/
def cls (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (v : RepSpace ρ) :
    associatedRep F E h ρ p.1 :=
  ⟨Associated.mk (F := RepSpace ρ) (frameBundle F E h) (p, v), rfl⟩

/-- For the defining representation `ρ = id`, `g ∈ GL_n(ℝ)` acts on `ℝⁿ` by matrix
multiplication. Fails for the trivial and the contragredient action. -/
theorem repSpace_id_smul (g : GL (Fin n) ℝ)
    (v : RepSpace (ContinuousMonoidHom.id (GL (Fin n) ℝ))) :
    ((g • v : RepSpace _) : Fin n → ℝ) = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ (v : Fin n → ℝ) :=
  rfl

/-- The Borel relation of `F(E) ×_ρ ℝᵏ`: `[p·g, v] = [p, ρ(g) v]`. Fails if `GL_n(ℝ)` acts on
`ℝᵏ` trivially or through the contragredient `(ρ g⁻¹)ᵀ`. -/
theorem mk_smul_eq (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (g : GL (Fin n) ℝ)
    (v : RepSpace ρ) :
    Associated.mk (F := RepSpace ρ) (frameBundle F E h) (op g • p, v) =
      Associated.mk (F := RepSpace ρ) (frameBundle F E h)
        (p, ((ρ g : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ (v : Fin k → ℝ)) :=
  (Quot.sound ⟨g, congrArg (Prod.mk (op g • p)) (inv_smul_smul g v).symm⟩).symm

/-- For `ρ = id`, `F(E) ×_ρ ℝⁿ` is `E`: two classes `[f, v]`, `[f', v']` over `b` (frames
`f, f' : ℝⁿ ≃ E_b`) are equal iff `f v = f' v'`. -/
theorem cls_id_eq_iff (b : B) (f f' : FrameBundle.Frame n E b) (v v' : Fin n → ℝ) :
    cls F E h (ContinuousMonoidHom.id _) ⟨b, f⟩ v = cls F E h (ContinuousMonoidHom.id _) ⟨b, f'⟩ v'
      ↔ f v = f' v' := by
  constructor
  · intro hq
    let Φ : (frameBundle F E h).Associated (RepSpace (ContinuousMonoidHom.id (GL (Fin n) ℝ))) →
        TotalSpace F E :=
      Quot.lift (fun q : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E) × (Fin n → ℝ) =>
        (⟨q.1.1, q.1.2 q.2⟩ : TotalSpace F E)) (by
          rintro ⟨⟨c, e⟩, w⟩ _ ⟨g, rfl⟩
          exact congrArg (TotalSpace.mk c) (congrArg e (toGL_symm_mulVec_inv g w)).symm)
    have h2 : (⟨b, f v⟩ : TotalSpace F E) = ⟨b, f' v'⟩ := congrArg (fun z => Φ z.1) hq
    exact TotalSpace.mk_inj.1 h2
  · intro hfv
    let A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := f'.trans f.symm
    have hp : op (FrameBundle.toGL n A) •
        (⟨b, f⟩ : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) = ⟨b, f'⟩ := by
      rw [FrameBundle.smul_def, unop_op, MulEquiv.symm_apply_apply]
      refine congrArg (TotalSpace.mk b) (LinearEquiv.ext fun w => ?_)
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, A]
    have hv : ((FrameBundle.toGL n A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v' = v := by
      rw [← toGL_symm_apply, MulEquiv.symm_apply_apply]
      simp only [LinearEquiv.trans_apply, ← hfv, LinearEquiv.symm_apply_apply, A]
    exact Subtype.ext ((congrArg (fun w => Associated.mk (F := RepSpace _) (frameBundle F E h)
      ((⟨b, f⟩ : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)), w)) hv.symm).trans
      ((mk_smul_eq F E h _ ⟨b, f⟩ (FrameBundle.toGL n A) v').symm.trans
        (congrArg (fun p => Associated.mk (F := RepSpace _) (frameBundle F E h) (p, v')) hp)))

/-- The local trivialisation at `x` reads `[p, v]` as `(π p, ρ(e_x(p)) v)`. Fails for the
trivial action (value `v`) and the contragredient one. -/
theorem localTriv_cls (x : B) (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    localTriv F E h ρ x (cls F E h ρ p v).1 = (p.1, ((ρ (FrameBundle.triv
      (FrameBundle.modelEquiv F h) E (trivializationAt F E x) p).2 : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) *ᵥ v) := by
  classical
  exact if_pos hp

/-- The identification of the fibre over `π p` with `ℝᵏ` sends `[p, v]` to `ρ(e(p)) v`. -/
theorem fiberEquiv_cls (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) :
    fiberEquiv F E h ρ p.1 (cls F E h ρ p v) = ((ρ (FrameBundle.triv
      (FrameBundle.modelEquiv F h) E (trivializationAt F E p.1) p).2 : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) *ᵥ v :=
  congrArg Prod.snd (localTriv_cls F E h ρ p.1 p v (mem_baseSet_trivializationAt F E p.1))

/-- The pretrivialisation at `x` reads `⟨π p, [p, v]⟩` as `(π p, ρ(e_x(p)) v)`. -/
theorem localPretriv_cls (x : B) (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    localPretriv F E h ρ x ⟨p.1, cls F E h ρ p v⟩ = (p.1, ((ρ (FrameBundle.triv
      (FrameBundle.modelEquiv F h) E (trivializationAt F E x) p).2 : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) *ᵥ v) :=
  congrArg (fun q : B × RepSpace ρ => (p.1, q.2)) (localTriv_cls F E h ρ x p v hp)

/-- The vector bundle's own trivialisation at `π p` (Mathlib's `trivializationAt`) reads
`⟨π p, [p, v]⟩` as `(π p, ρ(e(p)) v)`. -/
theorem trivializationAt_cls (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) :
    trivializationAt (RepSpace ρ) (associatedRep F E h ρ) p.1 ⟨p.1, cls F E h ρ p v⟩ =
      (p.1, ((ρ (FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E p.1)
        p).2 : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) :=
  localPretriv_cls F E h ρ p.1 p v (mem_baseSet_trivializationAt F E p.1)

/-- Addition in a fibre is that of the Borel construction: `[p, v] + [p, w] = [p, v + w]`. -/
theorem cls_add (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (v w : Fin k → ℝ) :
    cls F E h ρ p v + cls F E h ρ p w = cls F E h ρ p (v + w) := by
  apply (fiberEquiv F E h ρ p.1).injective
  refine ((fiberEquiv F E h ρ p.1).apply_symm_apply _).trans ?_
  exact (congrArg₂ (· + ·) (fiberEquiv_cls F E h ρ p v) (fiberEquiv_cls F E h ρ p w)).trans
    ((Matrix.mulVec_add _ v w).symm.trans (fiberEquiv_cls F E h ρ p (v + w)).symm)

/-- Scalar multiplication in a fibre is that of the Borel construction:
`c • [p, v] = [p, c • v]`. -/
theorem cls_smul (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (c : ℝ)
    (v : Fin k → ℝ) : c • cls F E h ρ p v = cls F E h ρ p (c • v) := by
  apply (fiberEquiv F E h ρ p.1).injective
  refine ((fiberEquiv F E h ρ p.1).apply_symm_apply _).trans ?_
  exact (congrArg (c • ·) (fiberEquiv_cls F E h ρ p v)).trans
    ((Matrix.mulVec_smul _ c v).symm.trans (fiberEquiv_cls F E h ρ p (c • v)).symm)

/-- Every fibre of `F(E) ×_ρ ℝᵏ` has dimension `k` (dimension zero when `k = 0`). -/
theorem finrank_associatedRep (b : B) : Module.finrank ℝ (associatedRep F E h ρ b) = k :=
  ((fiberEquiv F E h ρ b).linearEquiv ℝ).finrank_eq.trans (Module.finrank_fin_fun (R := ℝ))

/-- Every point of the fibre over `b` is a class `[f, v]`, whatever the frame `f` over `b`. -/
theorem exists_cls_eq {b : B} (f : FrameBundle.Frame n E b) (z : associatedRep F E h ρ b) :
    ∃ v : Fin k → ℝ, z = cls F E h ρ ⟨b, f⟩ v := by
  obtain ⟨w, hw⟩ := z
  induction w using Quot.ind with
  | mk q =>
    obtain ⟨⟨b', f'⟩, v'⟩ := q
    change b' = b at hw
    subst hw
    have hp : op (FrameBundle.toGL n (f'.trans f.symm)) •
        (⟨b', f⟩ : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) = ⟨b', f'⟩ := by
      rw [FrameBundle.smul_def, unop_op, MulEquiv.symm_apply_apply]
      refine congrArg (TotalSpace.mk b') (LinearEquiv.ext fun w => ?_)
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact ⟨((ρ (FrameBundle.toGL n (f'.trans f.symm)) : GL (Fin k) ℝ) :
      Matrix (Fin k) (Fin k) ℝ) *ᵥ v', Subtype.ext ((congrArg (fun p =>
        Associated.mk (F := RepSpace ρ) (frameBundle F E h) (p, v')) hp.symm).trans
          (mk_smul_eq F E h ρ ⟨b', f⟩ (FrameBundle.toGL n (f'.trans f.symm)) v'))⟩

/-- The base set of the pretrivialisation at `x` is that of the chart of `E` at `x`. -/
theorem localPretriv_baseSet (x : B) :
    (localPretriv F E h ρ x).baseSet = (trivializationAt F E x).baseSet :=
  rfl

/-- The inverse of the pretrivialisation at `x` sends `(π p, ρ(e_x(p)) v)` back to the class
`[p, v]`. -/
theorem localPretriv_symm_apply (x : B) (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    (localPretriv F E h ρ x).symm p.1 (((ρ (FrameBundle.triv (FrameBundle.modelEquiv F h) E
      (trivializationAt F E x) p).2 : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) =
      cls F E h ρ p v := by
  have h1 := (localPretriv F E h ρ x).symm_apply_apply_mk hp (cls F E h ρ p v)
  rw [localPretriv_cls F E h ρ x p v hp] at h1
  exact h1

/-- The pretrivialisation at `x` is additive on each fibre over its base set. -/
theorem localPretriv_add (x : B) {b : B} (hb : b ∈ (trivializationAt F E x).baseSet)
    (z w : associatedRep F E h ρ b) :
    (localPretriv F E h ρ x ⟨b, z + w⟩).2 =
      (localPretriv F E h ρ x ⟨b, z⟩).2 + (localPretriv F E h ρ x ⟨b, w⟩).2 :=
  haveI := (vectorPrebundle F E h ρ).pretrivialization_linear' (localPretriv F E h ρ x) ⟨x, rfl⟩
  ((localPretriv F E h ρ x).linear ℝ hb).map_add z w

/-- The pretrivialisation at `x` commutes with real scalars on each fibre over its base set. -/
theorem localPretriv_smul (x : B) {b : B} (hb : b ∈ (trivializationAt F E x).baseSet)
    (c : ℝ) (z : associatedRep F E h ρ b) :
    (localPretriv F E h ρ x ⟨b, c • z⟩).2 = c • (localPretriv F E h ρ x ⟨b, z⟩).2 :=
  haveI := (vectorPrebundle F E h ρ).pretrivialization_linear' (localPretriv F E h ρ x) ⟨x, rfl⟩
  ((localPretriv F E h ρ x).linear ℝ hb).map_smul c z

/-- The addition of the fibres does not depend on the chart or on the chosen basis of the model
fibre: the chart at any `x` reads the sum `[p, v] + [p, w]`, taken in the fibre over `π p`, as
`(π p, ρ(e_x(p)) (v + w))`, the reading of `[p, v + w]`. -/
theorem localPretriv_cls_add_cls (x : B)
    (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (v w : Fin k → ℝ)
    (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    localPretriv F E h ρ x ⟨p.1, cls F E h ρ p v + cls F E h ρ p w⟩ =
      (p.1, ((ρ (FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
        p).2 : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ (v + w)) :=
  (congrArg (fun z => localPretriv F E h ρ x ⟨p.1, z⟩) (cls_add F E h ρ p v w)).trans
    (localPretriv_cls F E h ρ x p (v + w) hp)

/-- The scalar multiplication of the fibres does not depend on the chart or on the chosen basis
of the model fibre: the chart at any `x` reads `c • [p, v]`, taken in the fibre over `π p`, as
`(π p, ρ(e_x(p)) (c • v))`, the reading of `[p, c • v]`. -/
theorem localPretriv_smul_cls (x : B)
    (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E)) (c : ℝ) (v : Fin k → ℝ)
    (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    localPretriv F E h ρ x ⟨p.1, c • cls F E h ρ p v⟩ =
      (p.1, ((ρ (FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
        p).2 : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ (c • v)) :=
  (congrArg (fun z => localPretriv F E h ρ x ⟨p.1, z⟩) (cls_smul F E h ρ p c v)).trans
    (localPretriv_cls F E h ρ x p (c • v) hp)

/-- Compatibility of the charts: over the overlap of the base sets at `x` and `y`, the chart at
`x` is the chart at `y` followed by `ρ` of the transition matrix of `E` from `y` to `x`. -/
theorem localPretriv_eq_mulVec_localPretriv (x y : B) {b : B}
    (hx : b ∈ (trivializationAt F E x).baseSet) (hy : b ∈ (trivializationAt F E y).baseSet)
    (z : associatedRep F E h ρ b) :
    ((localPretriv F E h ρ x ⟨b, z⟩).2 : Fin k → ℝ) =
      ((ρ (FrameBundle.toGL n (((FrameBundle.modelEquiv F h).symm.trans
        (Trivialization.coordChangeL ℝ (trivializationAt F E y) (trivializationAt F E x)
          b).toLinearEquiv).trans (FrameBundle.modelEquiv F h))) : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) *ᵥ ((localPretriv F E h ρ y ⟨b, z⟩).2 : Fin k → ℝ) := by
  obtain ⟨f, -⟩ := FrameBundle.exists_frame_triv_eq (FrameBundle.modelEquiv F h) E
    (trivializationAt F E y) hy 1
  obtain ⟨v, rfl⟩ := exists_cls_eq F E h ρ f z
  rw [localPretriv_cls F E h ρ x ⟨b, f⟩ v hx, localPretriv_cls F E h ρ y ⟨b, f⟩ v hy,
    FrameBundle.triv_eq_mul_triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
      (trivializationAt F E y) hx hy f, map_mul, Units.val_mul, Matrix.mulVec_mulVec]

/-- For the defining representation `ρ = id` the chart gives the charts of `E` back: the class
`[f, v]` is read as the vector `f v` of `E` is read by the chart of `E` at `x`, in the chosen
basis of the model fibre. -/
theorem localPretriv_id_cls (x : B) {b : B} (hb : b ∈ (trivializationAt F E x).baseSet)
    (f : FrameBundle.Frame n E b) (v : Fin n → ℝ) :
    localPretriv F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) x
        ⟨b, cls F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) ⟨b, f⟩ v⟩ =
      (b, FrameBundle.modelEquiv F h (trivializationAt F E x ⟨b, f v⟩).2) := by
  rw [localPretriv_cls F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) x ⟨b, f⟩ v hb]
  refine congrArg (Prod.mk b) ?_
  have h1 : (FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
      ⟨b, f⟩).2 = FrameBundle.chart (FrameBundle.modelEquiv F h) (trivializationAt F E x) hb f :=
    congrArg Prod.snd (FrameBundle.pretriv_apply (FrameBundle.modelEquiv F h) E
      (trivializationAt F E x) hb f)
  change ((FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
      ⟨b, f⟩).2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = _
  rw [h1, FrameBundle.chart, FrameBundle.toGL_mulVec]
  simp only [LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply]

/-- The chart does not read a class `[f, v]` off the vector `v` alone: for the defining
representation and `v ≠ 0`, two frames over one point give different readings of `v`. -/
theorem exists_localPretriv_id_cls_ne (x : B) {b : B}
    (hb : b ∈ (trivializationAt F E x).baseSet) {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ f f' : FrameBundle.Frame n E b,
      localPretriv F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) x
          ⟨b, cls F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) ⟨b, f⟩ v⟩ ≠
        localPretriv F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) x
          ⟨b, cls F E h (ContinuousMonoidHom.id (GL (Fin n) ℝ)) ⟨b, f'⟩ v⟩ := by
  obtain ⟨f, hf⟩ := FrameBundle.exists_frame_triv_eq (FrameBundle.modelEquiv F h) E
    (trivializationAt F E x) hb 1
  obtain ⟨f', hf'⟩ := FrameBundle.exists_frame_triv_eq (FrameBundle.modelEquiv F h) E
    (trivializationAt F E x) hb
    (FrameBundle.toGL n (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) 2 two_ne_zero))
  refine ⟨f, f', fun heq => hv ?_⟩
  rw [localPretriv_cls F E h _ x ⟨b, f⟩ v hb, localPretriv_cls F E h _ x ⟨b, f'⟩ v hb, hf,
    hf'] at heq
  have h2 : ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v =
      ((FrameBundle.toGL n (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) 2 two_ne_zero) :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := congrArg Prod.snd heq
  rw [Units.val_one, Matrix.one_mulVec, FrameBundle.toGL_mulVec,
    LinearEquiv.smulOfNeZero_apply, two_smul] at h2
  exact left_eq_add.1 h2

/-- For the trivial representation every chart reads the class `[p, v]` as `(π p, v)`. -/
theorem localPretriv_one_cls (x : B) (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
    (v : Fin k → ℝ) (hp : p.1 ∈ (trivializationAt F E x).baseSet) :
    localPretriv F E h (1 : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ) x ⟨p.1, cls F E h 1 p v⟩ =
      (p.1, v) := by
  rw [localPretriv_cls F E h 1 x p v hp]
  exact congrArg (Prod.mk p.1) (Matrix.one_mulVec v)

/-- For the trivial representation the charts at any two points agree where both are
defined: all transition maps are the identity. -/
theorem localPretriv_one_eq (x y : B)
    (q : TotalSpace (RepSpace (1 : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ)) (associatedRep F E h 1))
    (hx : q.proj ∈ (trivializationAt F E x).baseSet)
    (hy : q.proj ∈ (trivializationAt F E y).baseSet) :
    localPretriv F E h 1 x q = localPretriv F E h 1 y q := by
  obtain ⟨b, z⟩ := q
  replace hx : b ∈ (trivializationAt F E x).baseSet := hx
  replace hy : b ∈ (trivializationAt F E y).baseSet := hy
  obtain ⟨f, -⟩ := FrameBundle.exists_frame_triv_eq (FrameBundle.modelEquiv F h) E
    (trivializationAt F E x) hx 1
  obtain ⟨v, rfl⟩ := exists_cls_eq F E h 1 f z
  exact (localPretriv_one_cls F E h x ⟨b, f⟩ v hx).trans
    (localPretriv_one_cls F E h y ⟨b, f⟩ v hy).symm

/-- If the charts at any two points agree where both are defined, they glue to one
homeomorphism of the total space onto the product `B × ℝᵏ`, which over the base set of the
chart of `E` at `x` is the pretrivialisation at `x`. -/
theorem exists_homeomorph_prod_of_localPretriv_eq
    (hρ : ∀ (x y : B) (q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ)),
      q.proj ∈ (trivializationAt F E x).baseSet → q.proj ∈ (trivializationAt F E y).baseSet →
      localPretriv F E h ρ x q = localPretriv F E h ρ y q) :
    ∃ Φ : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) ≃ₜ B × RepSpace ρ,
      ∀ (x : B) (q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ)),
        q.proj ∈ (trivializationAt F E x).baseSet → Φ q = localPretriv F E h ρ x q := by
  let T := fun x : B => trivializationAt (RepSpace ρ) (associatedRep F E h ρ) x
  have hagree : ∀ x y q, q.proj ∈ (trivializationAt F E x).baseSet →
      q.proj ∈ (trivializationAt F E y).baseSet → T x q = T y q := hρ
  have hself : ∀ b : B, b ∈ (trivializationAt F E b).baseSet :=
    fun b => mem_baseSet_trivializationAt F E b
  have hsymm : ∀ (x : B) (y : B × RepSpace ρ), y.1 ∈ (trivializationAt F E x).baseSet →
      (T y.1).toOpenPartialHomeomorph.symm y = (T x).toOpenPartialHomeomorph.symm y := by
    intro x y hy
    have hq : ((T x).toOpenPartialHomeomorph.symm y).proj = y.1 := (T x).proj_symm_apply' hy
    have h1 : T y.1 ((T x).toOpenPartialHomeomorph.symm y) = y :=
      (hagree y.1 x _ (hq ▸ hself y.1) (hq ▸ hy)).trans ((T x).apply_symm_apply' hy)
    have h2 : (T x).toOpenPartialHomeomorph.symm y ∈ (T y.1).source :=
      (T y.1).mem_source.2 (hq ▸ hself y.1)
    exact (congrArg _ h1.symm).trans ((T y.1).left_inv h2)
  refine ⟨{ toFun := fun q => T q.proj q
            invFun := fun y => (T y.1).toOpenPartialHomeomorph.symm y
            left_inv := fun q => ?_
            right_inv := fun y => ?_
            continuous_toFun := continuous_iff_continuousAt.2 fun q => ?_
            continuous_invFun := continuous_iff_continuousAt.2 fun y => ?_ },
    fun x q hq => hagree q.proj x q (hself q.proj) hq⟩
  · have hq : q ∈ (T q.proj).source := (T q.proj).mem_source.2 (hself q.proj)
    have h1 : (T q.proj q).1 = q.proj := (T q.proj).coe_fst hq
    exact (hsymm q.proj _ (h1 ▸ hself q.proj)).trans ((T q.proj).left_inv hq)
  · have h1 : ((T y.1).toOpenPartialHomeomorph.symm y).proj = y.1 :=
      (T y.1).proj_symm_apply' (hself y.1)
    exact (hagree _ y.1 _ (h1 ▸ hself _) (h1 ▸ hself y.1)).trans
      ((T y.1).apply_symm_apply' (hself y.1))
  · have hq : q ∈ (T q.proj).source := (T q.proj).mem_source.2 (hself q.proj)
    refine ((T q.proj).continuousOn.continuousAt ((T q.proj).open_source.mem_nhds hq)).congr ?_
    filter_upwards [(T q.proj).open_source.mem_nhds hq] with q' hq'
    exact hagree q.proj q'.proj q' ((T q.proj).mem_source.1 hq') (hself q'.proj)
  · have hy : y ∈ (T y.1).target := (T y.1).mem_target.2 (hself y.1)
    refine ((T y.1).toOpenPartialHomeomorph.continuousAt_symm hy).congr ?_
    filter_upwards [(T y.1).open_target.mem_nhds hy] with y' hy'
    exact (hsymm y.1 y' ((T y.1).mem_target.1 hy')).symm

/-- For the trivial representation the associated bundle is the product `B × ℝᵏ`: the charts
glue to one homeomorphism of the total space onto the product. -/
theorem exists_homeomorph_prod_of_one :
    ∃ Φ : TotalSpace (RepSpace (1 : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ)) (associatedRep F E h 1) ≃ₜ
        B × RepSpace (1 : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ),
      ∀ (x : B) (q : TotalSpace (RepSpace (1 : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ))
        (associatedRep F E h 1)), q.proj ∈ (trivializationAt F E x).baseSet →
        Φ q = localPretriv F E h 1 x q :=
  exists_homeomorph_prod_of_localPretriv_eq F E h 1 (localPretriv_one_eq F E h)

/-- The pretrivialisation that the prebundle puts at `x` is `localPretriv x`. -/
theorem vectorPrebundle_pretrivializationAt (x : B) :
    (vectorPrebundle F E h ρ).pretrivializationAt x = localPretriv F E h ρ x :=
  rfl

/-- The atlas of the prebundle consists of the pretrivialisations `localPretriv x`. -/
theorem mem_pretrivializationAtlas_vectorPrebundle
    (e : Pretrivialization (RepSpace ρ) (π (RepSpace ρ) (associatedRep F E h ρ))) :
    e ∈ (vectorPrebundle F E h ρ).pretrivializationAtlas ↔ ∃ x, localPretriv F E h ρ x = e :=
  Iff.rfl

/-- The transition maps of the prebundle are `ρ` of the transition matrices of `E`: over the
overlap of the base sets at `x` and `y`, the change of coordinates from the chart at `y` to the
chart at `x` is `ρ(g_{xy}(b))`, with `g_{xy}(b)` the matrix of the transition of `E` from `y` to
`x` in the chosen basis of the model fibre. -/
theorem vectorPrebundle_coordChange (x y : B) {b : B}
    (hx : b ∈ (trivializationAt F E x).baseSet) (hy : b ∈ (trivializationAt F E y).baseSet)
    (v : RepSpace ρ) :
    ((vectorPrebundle F E h ρ).coordChange
        ((mem_pretrivializationAtlas_vectorPrebundle F E h ρ _).2 ⟨y, rfl⟩)
        ((mem_pretrivializationAtlas_vectorPrebundle F E h ρ _).2 ⟨x, rfl⟩) b v : Fin k → ℝ) =
      ((ρ (FrameBundle.toGL n (((FrameBundle.modelEquiv F h).symm.trans
        (Trivialization.coordChangeL ℝ (trivializationAt F E y) (trivializationAt F E x)
          b).toLinearEquiv).trans (FrameBundle.modelEquiv F h))) : GL (Fin k) ℝ) :
        Matrix (Fin k) (Fin k) ℝ) *ᵥ (v : Fin k → ℝ) := by
  rw [VectorPrebundle.coordChange_apply _ _ _ ⟨hy, hx⟩,
    localPretriv_eq_mulVec_localPretriv F E h ρ x y hx hy]
  exact congrArg _ (congrArg Prod.snd ((localPretriv F E h ρ y).apply_mk_symm hy v))

/-- The topology that the prebundle puts on the total space is that of the Borel construction:
`⟨b, z⟩ ↦ z` is a homeomorphism from the total space onto `F(E) ×_ρ ℝᵏ` with its quotient
topology. -/
theorem isHomeomorph_val_vectorPrebundle :
    @IsHomeomorph _ _ (vectorPrebundle F E h ρ).totalSpaceTopology _
      (fun q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) => q.2.1) :=
  (isHomeomorph_totalSpace_val F E h ρ).1

/-- A bundle whose transition is not the identity: for the line bundle `halfLineCore` over the
two-point space, whose chart at `true` is half its chart at `false`, and the defining
representation of `GL₁(ℝ)`, the chart of the associated bundle at `true` reads every point as
half of what the chart at `false` reads. -/
theorem localPretriv_halfLineCore (b : Bool)
    (z : associatedRep ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
      (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) b) :
    ((localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
        (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) true ⟨b, z⟩).2 : Fin 1 → ℝ) =
      (1 / 2 : ℝ) • ((localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
        (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false ⟨b, z⟩).2 : Fin 1 → ℝ) :=
  (localPretriv_eq_mulVec_localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
    (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) true false
    (mem_baseSet_trivializationAt_halfLineCore true b)
    (mem_baseSet_trivializationAt_halfLineCore false b) z).trans
    (toGL_coordChangeL_halfLineCore_mulVec _ b _)

/-- The two charts of the bundle associated to `halfLineCore` and the defining representation
do not agree, although both are defined everywhere: the charts `localPretriv x` are not one
global trivialisation, and the hypothesis of `exists_homeomorph_prod_of_localPretriv_eq` fails
for this bundle. -/
theorem exists_localPretriv_halfLineCore_ne :
    ∃ q : TotalSpace (RepSpace (ContinuousMonoidHom.id (GL (Fin 1) ℝ)))
        (associatedRep ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
          (ContinuousMonoidHom.id (GL (Fin 1) ℝ))),
      localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
          (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) true q ≠
        localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
          (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false q := by
  have hb : true ∈ (localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
      (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false).baseSet :=
    mem_baseSet_trivializationAt_halfLineCore false true
  refine ⟨⟨true, (localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
    (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false).symm true (fun _ => 1)⟩, fun heq => ?_⟩
  have h1 := localPretriv_halfLineCore true ((localPretriv ℝ halfLineCore.Fiber
    (Module.finrank_self ℝ) (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false).symm true
      (fun _ => 1))
  rw [congrArg Prod.snd heq, congrArg Prod.snd ((localPretriv ℝ halfLineCore.Fiber
    (Module.finrank_self ℝ) (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) false).apply_mk_symm hb
      (fun _ => 1))] at h1
  have h2 : (1 : ℝ) = 1 / 2 * 1 := congrFun h1 0
  norm_num at h2

/-- The line bundle `halfLineCore` over the two-point space has one chart at each point, both
defined over the whole space, and its transition from the chart at `false` to the chart at
`true` is multiplication by `1/2`. For this bundle and the defining representation of `GL₁(ℝ)`,
the transition of the prebundle from the chart at `false` to the chart at `true` is
multiplication by `1/2` as well. -/
theorem vectorPrebundle_coordChange_halfLineCore (b : Bool)
    (v : RepSpace (ContinuousMonoidHom.id (GL (Fin 1) ℝ))) :
    halfLineCore.baseSet b = univ ∧
      (∀ w : ℝ, halfLineCore.coordChange false true b w = (1 / 2 : ℝ) • w) ∧
      ((vectorPrebundle ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
        (ContinuousMonoidHom.id (GL (Fin 1) ℝ))).coordChange
        ((mem_pretrivializationAtlas_vectorPrebundle ℝ halfLineCore.Fiber
          (Module.finrank_self ℝ) (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) _).2 ⟨false, rfl⟩)
        ((mem_pretrivializationAtlas_vectorPrebundle ℝ halfLineCore.Fiber
          (Module.finrank_self ℝ) (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) _).2 ⟨true, rfl⟩)
        b v : Fin 1 → ℝ) = (1 / 2 : ℝ) • (v : Fin 1 → ℝ) :=
  ⟨rfl, fun _ => rfl, (vectorPrebundle_coordChange ℝ halfLineCore.Fiber (Module.finrank_self ℝ)
    (ContinuousMonoidHom.id (GL (Fin 1) ℝ)) true false
    (mem_baseSet_trivializationAt_halfLineCore true b)
    (mem_baseSet_trivializationAt_halfLineCore false b) v).trans
    (toGL_coordChangeL_halfLineCore_mulVec _ b _)⟩

/-- The square of the determinant as a continuous representation `GL_n(ℝ) → GL_1(ℝ)`,
`g ↦ (det g)²` (a representation other than the identity). -/
def detSq (n : ℕ) : GL (Fin n) ℝ →ₜ* GL (Fin 1) ℝ where
  toMonoidHom := (Units.map
    (Matrix.scalar (Fin 1) : ℝ →+* Matrix (Fin 1) (Fin 1) ℝ).toMonoidHom).comp
      ((powMonoidHom 2).comp Matrix.GeneralLinearGroup.det)
  continuous_toFun := (Continuous.units_map _
    (continuous_id.matrix_diagonal.comp (continuous_pi fun _ => continuous_id))).comp
      ((continuous_pow 2).comp Matrix.GeneralLinearGroup.continuous_det)

/-- The matrix `detSq n g` multiplies every vector by `(det g)²`. -/
theorem detSq_mulVec {n : ℕ} (g : GL (Fin n) ℝ) (v : Fin 1 → ℝ) :
    ((detSq n g : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v =
      ((g : Matrix (Fin n) (Fin n) ℝ).det ^ 2) • v := by
  have h1 : ((detSq n g : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal fun _ => (g : Matrix (Fin n) (Fin n) ℝ).det ^ 2 := rfl
  rw [h1]
  exact funext fun i => Matrix.mulVec_diagonal _ v i

/-- A representation other than the identity: for the line bundle `halfLineCore`, whose
transition from the chart at `false` to the chart at `true` is multiplication by `1/2`, and the
square of the determinant `g ↦ (det g)²`, the transition of the prebundle between the same
charts is multiplication by `1/4`. -/
theorem vectorPrebundle_coordChange_halfLineCore_detSq (b : Bool) (v : RepSpace (detSq 1)) :
    ((vectorPrebundle ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1)).coordChange
        ((mem_pretrivializationAtlas_vectorPrebundle ℝ halfLineCore.Fiber
          (Module.finrank_self ℝ) (detSq 1) _).2 ⟨false, rfl⟩)
        ((mem_pretrivializationAtlas_vectorPrebundle ℝ halfLineCore.Fiber
          (Module.finrank_self ℝ) (detSq 1) _).2 ⟨true, rfl⟩)
        b v : Fin 1 → ℝ) = (1 / 4 : ℝ) • (v : Fin 1 → ℝ) :=
  (vectorPrebundle_coordChange ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1) true
    false (mem_baseSet_trivializationAt_halfLineCore true b)
    (mem_baseSet_trivializationAt_halfLineCore false b) v).trans ((detSq_mulVec _ _).trans
      (congrArg (· • (v : Fin 1 → ℝ)) (by rw [det_toGL_coordChangeL_halfLineCore]; norm_num)))

/-- For the same bundle and representation, the chart of the associated bundle at `true` reads
every point as a quarter of what the chart at `false` reads. -/
theorem localPretriv_halfLineCore_detSq (b : Bool)
    (z : associatedRep ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1) b) :
    ((localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1) true ⟨b, z⟩).2 :
        Fin 1 → ℝ) =
      (1 / 4 : ℝ) • ((localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1) false
        ⟨b, z⟩).2 : Fin 1 → ℝ) :=
  (localPretriv_eq_mulVec_localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1)
    true false (mem_baseSet_trivializationAt_halfLineCore true b)
    (mem_baseSet_trivializationAt_halfLineCore false b) z).trans ((detSq_mulVec _ _).trans
      (congrArg (· • ((localPretriv ℝ halfLineCore.Fiber (Module.finrank_self ℝ) (detSq 1) false
        ⟨b, z⟩).2 : Fin 1 → ℝ)) (by rw [det_toGL_coordChangeL_halfLineCore]; norm_num)))

end Bundle.AssociatedRep
