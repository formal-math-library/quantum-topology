import Canon.Other.Proofs.TQFT.Extended.Arcs
import Canon.Other.Proofs.TQFT.Extended.Relabelling.Basic
import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# Relabellings of Moore bordisms

Relabellings can be composed, concatenated and put side by side, and are diffeomorphisms. Arcs
over a bijection are relabelled cylinders.

## Main definitions

* The inverse, composite, concatenation and disjoint union of relabellings.
* `MooreBordism.Relabelling.ofPoints`, `MooreBordism.Relabelling.arcs`: those of cylinders by
  bijections.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε]

namespace BordismPoints.DiffeoRep

variable {X X' X'' : BordismPoints ε}

/-- The composite of two bijections: first `e`, then `e'`. -/
@[simps]
protected def trans (e : X.DiffeoRep X') (e' : X'.DiffeoRep X'') : X.DiffeoRep X'' where
  toFun := e'.toFun ∘ e.toFun
  invFun := e.invFun ∘ e'.invFun
  isSignedMap_toFun := e'.isSignedMap_toFun.comp e.isSignedMap_toFun
  isSignedMap_invFun := e.isSignedMap_invFun.comp e'.isSignedMap_invFun
  left_inv p hp := by simp [e'.left_inv (e.isSignedMap_toFun.1 hp), e.left_inv hp]
  right_inv p hp := by simp [e.right_inv (e'.isSignedMap_invFun.1 hp), e'.right_inv hp]

end BordismPoints.DiffeoRep

namespace SignedSubmanifold

/-- A signed map of submanifolds of a product with the line moves to their translates. -/
theorem IsSignedMap.translate {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {d : ℕ} {A : SignedSubmanifold ε d (ℝ × V)}
    {B : SignedSubmanifold ε d (ℝ × V')} {f : ℝ × V → ℝ × V'} (hf : IsSignedMap f A B) (c : ℝ) :
    IsSignedMap (fun q => f (q - (c, 0)) + (c, 0)) (A.translate c) (B.translate c) := by
  refine ((isSignedMap_map (lineTranslation _ c) (subset_univ _)).comp
    (hf.comp (isSignedMap_map_inv (lineTranslation _ c) (subset_univ _)))).congr fun q _ => ?_
  show f (q - (c, 0)) + (c, 0) = ((f (q.1 - c, q.2)).1 + c, (f (q.1 - c, q.2)).2)
  rw [show q - (c, 0) = (q.1 - c, q.2) by simp [Prod.ext_iff]]
  simp [Prod.ext_iff]

end SignedSubmanifold

variable {W W' X X' X'' Y Y' Y'' Z Z' : BordismPoints ε}

namespace MooreBordism

namespace Relabelling

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'} {P : MooreBordism X'' Y''}

/-- A relabelling keeps time backwards too. -/
theorem fst_invFun (φ : M.Relabelling N) {q : ℝ × BordismAmbient}
    (hq : q ∈ N.toSubmanifold.carrier) : (φ.invFun q).1 = q.1 := by
  conv_rhs => rw [← φ.right_inv hq, φ.fst_toFun _ (φ.isSignedMap_invFun.1 hq)]

/-- The inverse map is the inverse bijection near either end. -/
theorem exists_collar_invFun (φ : M.Relabelling N) : ∃ δ > 0, ∀ q ∈ N.toSubmanifold.carrier,
    (q.1 < δ → φ.invFun q = (q.1, φ.source.invFun q.2)) ∧
      (N.length - δ < q.1 → φ.invFun q = (q.1, φ.target.invFun q.2)) := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  obtain ⟨δ', hδ', hX, hY⟩ := M.exists_collar
  have hle : min δ δ' ≤ δ ∧ min δ δ' ≤ δ' := ⟨min_le_left _ _, min_le_right _ _⟩
  refine ⟨min δ δ', lt_min hδ hδ', fun q hq => ?_⟩
  have hp := φ.isSignedMap_invFun.1 hq
  have ht := φ.fst_invFun hq
  refine ⟨fun hq' => ?_, fun hq' => ?_⟩
  · have e := (h _ hp).1 (by linarith)
    have hu : (φ.invFun q).2 ∈ X.toSubmanifold.carrier :=
      ((hX _ ⟨show (φ.invFun q).1 < δ' by linarith, trivial⟩).1.1 hp).2
    rw [φ.right_inv hq] at e
    conv_rhs => rw [e]
    rw [φ.source.left_inv hu]
  · rw [← φ.length_eq] at hq'
    have e := (h _ hp).2 (by linarith)
    have hu : (φ.invFun q).2 ∈ Y.toSubmanifold.carrier :=
      ((hY _ ⟨show M.length - δ' < (φ.invFun q).1 by linarith, trivial⟩).1.1 hp).2
    rw [φ.right_inv hq] at e
    conv_rhs => rw [e]
    rw [φ.target.left_inv hu]

/-- The inverse. -/
protected def symm (φ : M.Relabelling N) : N.Relabelling M :=
  ⟨((φ.invFun, φ.toFun), φ.source.symm, φ.target.symm),
    φ.isSignedMap_invFun,
    φ.isSignedMap_toFun,
    φ.right_inv,
    φ.left_inv,
    fun _ hq => φ.fst_invFun hq,
    φ.length_eq.symm,
    φ.exists_collar_invFun⟩

@[simp]
theorem symm_toFun (φ : M.Relabelling N) :
    (φ.symm).toFun = φ.invFun :=
  rfl

@[simp]
theorem symm_invFun (φ : M.Relabelling N) :
    (φ.symm).invFun = φ.toFun :=
  rfl

@[simp]
theorem symm_source (φ : M.Relabelling N) :
    (φ.symm).source = φ.source.symm :=
  rfl

@[simp]
theorem symm_target (φ : M.Relabelling N) :
    (φ.symm).target = φ.target.symm :=
  rfl

/-- Near either end a composite is the composite of the bijections. -/
theorem exists_collar_trans (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    ∃ δ > 0, ∀ p ∈ M.toSubmanifold.carrier,
      (p.1 < δ → (ψ.toFun ∘ φ.toFun) p = (p.1, (φ.source.trans ψ.source).toFun p.2)) ∧
        (M.length - δ < p.1 →
          (ψ.toFun ∘ φ.toFun) p = (p.1, (φ.target.trans ψ.target).toFun p.2)) := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  obtain ⟨δ', hδ', h'⟩ := ψ.exists_collar
  refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
  have hm := φ.isSignedMap_toFun.1 hp
  refine ⟨fun hp' => ?_, fun hp' => ?_⟩
  · have e := (h p hp).1 (hp'.trans_le (min_le_left _ _))
    simp only [Function.comp_apply, BordismPoints.DiffeoRep.trans_toFun]
    rw [(h' _ hm).1 (by rw [φ.fst_toFun p hp]; exact hp'.trans_le (min_le_right _ _)), e]
  · have e := (h p hp).2 (by linarith [min_le_left δ δ'])
    simp only [Function.comp_apply, BordismPoints.DiffeoRep.trans_toFun]
    rw [(h' _ hm).2 (by
      rw [φ.fst_toFun p hp, ← φ.length_eq]; linarith [min_le_right δ δ']), e]

/-- Composed inverse maps invert composed maps. -/
theorem leftInvOn_trans (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    LeftInvOn (φ.invFun ∘ ψ.invFun) (ψ.toFun ∘ φ.toFun) M.toSubmanifold.carrier :=
  fun p hp => by simp [ψ.left_inv (φ.isSignedMap_toFun.1 hp), φ.left_inv hp]

/-- Composed maps invert composed inverse maps. -/
theorem rightInvOn_trans (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    LeftInvOn (ψ.toFun ∘ φ.toFun) (φ.invFun ∘ ψ.invFun) P.toSubmanifold.carrier :=
  fun p hp => by simp [φ.right_inv (ψ.isSignedMap_invFun.1 hp), ψ.right_inv hp]

/-- Composed maps keep time. -/
theorem fst_trans (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    ∀ p ∈ M.toSubmanifold.carrier, ((ψ.toFun ∘ φ.toFun) p).1 = p.1 :=
  fun p hp => by simp [ψ.fst_toFun _ (φ.isSignedMap_toFun.1 hp), φ.fst_toFun p hp]

/-- The composite: first `φ`, then `ψ`. -/
protected def trans (φ : M.Relabelling N) (ψ : N.Relabelling P) : M.Relabelling P :=
  ⟨((ψ.toFun ∘ φ.toFun, φ.invFun ∘ ψ.invFun), φ.source.trans ψ.source, φ.target.trans ψ.target),
    ψ.isSignedMap_toFun.comp φ.isSignedMap_toFun,
    φ.isSignedMap_invFun.comp ψ.isSignedMap_invFun,
    leftInvOn_trans φ ψ, rightInvOn_trans φ ψ, fst_trans φ ψ,
    φ.length_eq.trans ψ.length_eq,
    exists_collar_trans φ ψ⟩

@[simp]
theorem trans_toFun (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    (φ.trans ψ).toFun = ψ.toFun ∘ φ.toFun :=
  rfl

@[simp]
theorem trans_invFun (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    (φ.trans ψ).invFun = φ.invFun ∘ ψ.invFun :=
  rfl

@[simp]
theorem trans_source (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    (φ.trans ψ).source = φ.source.trans ψ.source :=
  rfl

@[simp]
theorem trans_target (φ : M.Relabelling N) (ψ : N.Relabelling P) :
    (φ.trans ψ).target = φ.target.trans ψ.target :=
  rfl

/-- Far out at both ends a relabelling commutes with translation in time. -/
theorem shift_toFun (φ : M.Relabelling N) :
    IsShiftAtEnds Prod.fst (1, 0) φ.toFun M.toSubmanifold.carrier := fun R' => by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  refine ⟨max |R'| M.length, fun p hp => ⟨fun hR => ?_, fun hR => ?_⟩⟩
  · have h1 : M.length < p.1 := (le_max_right _ _).trans_lt hR
    refine ⟨by rw [φ.fst_toFun p hp]; linarith [le_abs_self R', le_max_left |R'| M.length],
      fun a ha => ?_⟩
    have hpa : p + a • ((1, 0) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_length_le (by simp; linarith)).1.2
        ⟨trivial, by simpa using ((M.mem_iff_of_length_le h1.le).1.1 hp).2⟩
    rw [(h p hp).2 (by linarith), (h _ hpa).2 (by simp; linarith)]
    simp
  · have h1 : p.1 < 0 := by linarith [M.length_nonneg, le_max_right |R'| M.length]
    refine ⟨by rw [φ.fst_toFun p hp]; linarith [le_abs_self R', le_max_left |R'| M.length],
      fun a ha => ?_⟩
    have hpa : p + a • ((1, 0) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_neg (by simp; linarith)).1.2
        ⟨trivial, by simpa using ((M.mem_iff_of_neg h1.le).1.1 hp).2⟩
    rw [(h p hp).1 (by linarith), (h _ hpa).1 (by simp; linarith)]
    simp

/-- A relabelling as a diffeomorphism. -/
@[simps]
def toDiffeo (φ : M.Relabelling N) : M.Diffeo N where
  toFun := φ.toFun
  invFun := φ.invFun
  isSignedMap_toFun := φ.isSignedMap_toFun
  isSignedMap_invFun := φ.isSignedMap_invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  shift_toFun := φ.shift_toFun
  shift_invFun := φ.symm.shift_toFun

/-- Before time zero a relabelling is its bijection at the source. -/
theorem toFun_of_nonpos (φ : M.Relabelling N) {p : ℝ × BordismAmbient}
    (hp : p ∈ M.toSubmanifold.carrier) (h : p.1 ≤ 0) :
    φ.toFun p = (p.1, φ.source.toFun p.2) := by
  obtain ⟨δ, hδ, hφ⟩ := φ.exists_collar
  exact (hφ p hp).1 (h.trans_lt hδ)

/-- After the length a relabelling is its bijection at the target. -/
theorem toFun_of_length_le (φ : M.Relabelling N) {p : ℝ × BordismAmbient}
    (hp : p ∈ M.toSubmanifold.carrier) (h : M.length ≤ p.1) :
    φ.toFun p = (p.1, φ.target.toFun p.2) := by
  obtain ⟨δ, hδ, hφ⟩ := φ.exists_collar
  exact (hφ p hp).2 (by linarith)

/-- Cylinders of one length over a bijection of points. -/
def ofPoints (e : X.DiffeoRep X') (L : ℝ) (hL : 0 ≤ L) :
    (idOfLength X L hL).Relabelling (idOfLength X' L hL) :=
  ⟨((Prod.map id e.toFun, Prod.map id e.invFun), e, e),
    e.isSignedMap_toFun.cylinder,
    e.isSignedMap_invFun.cylinder,
    fun _ hp => Prod.ext rfl (e.left_inv hp.2),
    fun _ hp => Prod.ext rfl (e.right_inv hp.2),
    fun _ _ => rfl,
    rfl,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

@[simp]
theorem ofPoints_toFun (e : X.DiffeoRep X') (L : ℝ) (hL : 0 ≤ L) :
    (ofPoints e L hL).toFun = Prod.map id e.toFun :=
  rfl

@[simp]
theorem ofPoints_invFun (e : X.DiffeoRep X') (L : ℝ) (hL : 0 ≤ L) :
    (ofPoints e L hL).invFun = Prod.map id e.invFun :=
  rfl

@[simp]
theorem ofPoints_source (e : X.DiffeoRep X') (L : ℝ) (hL : 0 ≤ L) :
    (ofPoints e L hL).source = e :=
  rfl

@[simp]
theorem ofPoints_target (e : X.DiffeoRep X') (L : ℝ) (hL : 0 ≤ L) :
    (ofPoints e L hL).target = e :=
  rfl

/-- The map onto the arcs over a bijection is the identity near their start and the bijection
near their end. -/
theorem exists_collar_arcs (e : X.DiffeoRep X') :
    ∃ δ > 0, ∀ p ∈ (idOfLength X 1 zero_le_one).toSubmanifold.carrier,
      (p.1 < δ → arcsMap e.toFun p = (p.1, (BordismPoints.DiffeoRep.refl X).toFun p.2)) ∧
        ((idOfLength X 1 zero_le_one).length - δ < p.1 →
          arcsMap e.toFun p = (p.1, e.toFun p.2)) :=
  ⟨1 / 8, by norm_num, fun _ _ => ⟨fun h => arcsMap_of_le e h.le,
    fun h => arcsMap_of_ge e (by
      change (1 : ℝ) - 1 / 8 < _ at h
      linarith)⟩⟩

/-- The arcs over a bijection are a relabelled cylinder of length one. -/
def arcs (e : X.DiffeoRep X') : (idOfLength X 1 zero_le_one).Relabelling (MooreBordism.arcs e) :=
  ⟨((arcsMap e.toFun, arcsInvMap e.toFun X.toSubmanifold.carrier), .refl X, e),
    e.isSignedMap_arcsMap,
    e.isSignedMap_arcsInvMap,
    e.leftInvOn_arcsInvMap,
    rightInvOn_arcsInvMap e,
    fun _ _ => rfl,
    rfl,
    exists_collar_arcs e⟩

@[simp]
theorem arcs_source (e : X.DiffeoRep X') :
    (arcs e).source = .refl X :=
  rfl

@[simp]
theorem arcs_target (e : X.DiffeoRep X') :
    (arcs e).target = e :=
  rfl

/-- Near the time where two bordisms are joined, relabellings of them that match there agree. -/
theorem exists_junction {A : MooreBordism X Y} {B : MooreBordism Y Z} {A' : MooreBordism X' Y'}
    {B' : MooreBordism Y' Z'} (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    ∃ η > 0,
      AgreeOn (Iio (A.length + η) ×ˢ univ) (A.comp B).toSubmanifold A.toSubmanifold ∧
      AgreeOn (Ioi (A.length - η) ×ˢ univ) (A.comp B).toSubmanifold
        (B.toSubmanifold.translate A.length) ∧
      ∀ p ∈ (A.comp B).toSubmanifold.carrier, A.length - η < p.1 → p.1 < A.length + η →
        φ.toFun p = ψ.toFun (p - (A.length, 0)) + (A.length, 0) := by
  obtain ⟨δ, hδ, hl, hr⟩ := A.comp_agreeOn_left B
  obtain ⟨δ₁, hδ₁, h₁⟩ := φ.exists_collar
  obtain ⟨δ₂, hδ₂, h₂⟩ := ψ.exists_collar
  obtain ⟨δ₃, hδ₃, -, hY⟩ := A.exists_collar
  set η := min (min δ δ₁) (min δ₂ δ₃)
  have hη : η ≤ δ ∧ η ≤ δ₁ ∧ η ≤ δ₂ ∧ η ≤ δ₃ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η, lt_min (lt_min hδ hδ₁) (lt_min hδ₂ hδ₃),
    hl.mono fun q hq => ⟨show q.1 < A.length + δ by linarith [mem_Iio.1 hq.1], trivial⟩,
    hr.mono fun q hq => ⟨show A.length - δ < q.1 by linarith [mem_Ioi.1 hq.1], trivial⟩,
    fun p hp h₃ h₄ => ?_⟩
  have hA := (hl p ⟨show p.1 < A.length + δ by linarith, trivial⟩).1.1 hp
  have hB : (p.1 - A.length, p.2) ∈ B.toSubmanifold.carrier :=
    (B.toSubmanifold.mem_translate _ p).1
      ((hr p ⟨show A.length - δ < p.1 by linarith, trivial⟩).1.1 hp)
  have hu : p.2 ∈ Y.toSubmanifold.carrier :=
    ((hY p ⟨show A.length - δ₃ < p.1 by linarith, trivial⟩).1.1 hA).2
  rw [(h₁ p hA).2 (by linarith), show p - (A.length, 0) = (p.1 - A.length, p.2) by
    simp [Prod.ext_iff], (h₂ _ hB).1 (show p.1 - A.length < δ₂ by linarith), h hu]
  simp

/-- The map of a concatenation of relabellings: the first up to the length of the first bordism,
then the second. -/
def hcompFun (L : ℝ) (f g : ℝ × BordismAmbient → ℝ × BordismAmbient)
    (p : ℝ × BordismAmbient) : ℝ × BordismAmbient :=
  if p.1 ≤ L then f p else g (p - (L, 0)) + (L, 0)

variable {A : MooreBordism X Y} {B : MooreBordism Y Z} {A' : MooreBordism X' Y'}
  {B' : MooreBordism Y' Z'}

/-- The concatenated map is signed and is either map on a neighbourhood of its range of times. -/
theorem hcompFun_spec (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    IsSignedMap (hcompFun A.length φ.toFun ψ.toFun) (A.comp B).toSubmanifold
        (A'.comp B').toSubmanifold ∧
      ∃ η > 0, ∀ p ∈ (A.comp B).toSubmanifold.carrier,
        (hcompFun A.length φ.toFun ψ.toFun p).1 = p.1 ∧
          (p.1 < A.length + η → p ∈ A.toSubmanifold.carrier ∧
            hcompFun A.length φ.toFun ψ.toFun p = φ.toFun p) ∧
          (A.length - η < p.1 → p - (A.length, 0) ∈ B.toSubmanifold.carrier ∧
            hcompFun A.length φ.toFun ψ.toFun p =
              ψ.toFun (p - (A.length, 0)) + (A.length, 0)) := by
  classical
  obtain ⟨η₁, hη₁, hl, hr, hj⟩ := exists_junction φ ψ h
  obtain ⟨η₂, hη₂, hl', hr'⟩ := A'.comp_agreeOn_left B'
  set η := min η₁ η₂
  have hη : η ≤ η₁ ∧ η ≤ η₂ ∧ 0 < η := ⟨min_le_left _ _, min_le_right _ _, lt_min hη₁ hη₂⟩
  have hmA : ∀ p ∈ (A.comp B).toSubmanifold.carrier, p.1 < A.length + η →
      p ∈ A.toSubmanifold.carrier := fun p hp hp' =>
    (hl p ⟨show p.1 < A.length + η₁ by linarith, trivial⟩).1.1 hp
  have hmB : ∀ p ∈ (A.comp B).toSubmanifold.carrier, A.length - η < p.1 →
      p - (A.length, 0) ∈ B.toSubmanifold.carrier := fun p hp hp' => by
    rw [show p - (A.length, 0) = (p.1 - A.length, p.2) by simp [Prod.ext_iff]]
    exact (B.toSubmanifold.mem_translate _ p).1
      ((hr p ⟨show A.length - η₁ < p.1 by linarith, trivial⟩).1.1 hp)
  have htime : ∀ p ∈ (A.comp B).toSubmanifold.carrier, A.length - η < p.1 →
      (ψ.toFun (p - (A.length, 0)) + (A.length, 0)).1 = p.1 := fun p hp hp' => by
    simp [ψ.fst_toFun _ (hmB p hp hp')]
  have hband : ∀ p ∈ (A.comp B).toSubmanifold.carrier, A.length - η < p.1 → p.1 < A.length + η →
      φ.toFun p = ψ.toFun (p - (A.length, 0)) + (A.length, 0) :=
    fun p hp h₁ h₂ => hj p hp (by linarith) (by linarith)
  have hleft : ∀ p ∈ (A.comp B).toSubmanifold.carrier, p.1 < A.length + η →
      hcompFun A.length φ.toFun ψ.toFun p = φ.toFun p := fun p hp hp' => by
    unfold hcompFun
    split_ifs with hc
    · rfl
    · exact (hband p hp (by linarith [not_le.1 hc]) hp').symm
  have hright : ∀ p ∈ (A.comp B).toSubmanifold.carrier, A.length - η < p.1 →
      hcompFun A.length φ.toFun ψ.toFun p = ψ.toFun (p - (A.length, 0)) + (A.length, 0) :=
    fun p hp hp' => by
    unfold hcompFun
    split_ifs with hc
    · exact hband p hp hp' (by linarith)
    · rfl
  refine ⟨?_, η, hη.2.2, fun p hp => ⟨?_, fun h => ⟨hmA p hp h, hleft p hp h⟩,
    fun h => ⟨hmB p hp h, hright p hp h⟩⟩⟩
  · refine (IsSignedMap.piecewise (U := Iio (A.length + η) ×ˢ univ)
      (W := Ioi (A.length - η) ×ˢ univ) (U' := Iio (A.length + η) ×ˢ univ)
      (W' := Ioi (A.length - η) ×ˢ univ) (isOpen_Iio.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ) (fun q _ => ?_)
      (hl.mono fun q hq => ⟨show q.1 < A.length + η₁ by linarith [mem_Iio.1 hq.1], trivial⟩)
      (hr.mono fun q hq => ⟨show A.length - η₁ < q.1 by linarith [mem_Ioi.1 hq.1], trivial⟩)
      (hl'.mono fun q hq => ⟨show q.1 < A'.length + η₂ by
        linarith [mem_Iio.1 hq.1, φ.length_eq], trivial⟩)
      (B' := B'.toSubmanifold.translate A.length)
      ?_ φ.isSignedMap_toFun (ψ.isSignedMap_toFun.translate A.length)
      (fun q hq => ⟨show (φ.toFun q).1 < A.length + η by
        rw [φ.fst_toFun q (hmA q hq.1 hq.2.1)]; exact hq.2.1, trivial⟩)
      (fun q hq => ⟨show A.length - η < (ψ.toFun (q - (A.length, 0)) + (A.length, 0)).1 by
        rw [htime q hq.1 hq.2.1]; exact hq.2.1, trivial⟩)
      fun q hq => hband q hq.1 hq.2.2.1 hq.2.1.1).congr fun q hq => ?_
    · rcases lt_or_ge q.1 (A.length + η) with h' | h'
      · exact Or.inl ⟨h', trivial⟩
      · exact Or.inr ⟨show A.length - η < q.1 by linarith, trivial⟩
    · rw [φ.length_eq]
      exact hr'.mono fun q hq => ⟨show A'.length - η₂ < q.1 by
        linarith [mem_Ioi.1 hq.1, φ.length_eq], trivial⟩
    · by_cases hc : q.1 < A.length + η
      · simp [hc, hleft q hq hc]
      · simp [hc, hright q hq (by linarith)]
  · rcases lt_or_ge p.1 (A.length + η) with h | h
    · rw [hleft p hp h, φ.fst_toFun p (hmA p hp h)]
    · rw [hright p hp (by linarith), htime p hp (by linarith)]

/-- The inverses of matching relabellings match. -/
theorem eqOn_invFun_junction (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    EqOn φ.symm.target.toFun ψ.symm.source.toFun Y'.toSubmanifold.carrier := fun u hu => by
  show φ.target.invFun u = ψ.source.invFun u
  have hv := φ.target.isSignedMap_invFun.1 hu
  conv_rhs => rw [← φ.target.right_inv hu, h hv, ψ.source.left_inv hv]

/-- The concatenations of matching relabellings and of their inverses are inverse. -/
theorem leftInvOn_hcompFun (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    LeftInvOn (hcompFun A'.length φ.invFun ψ.invFun) (hcompFun A.length φ.toFun ψ.toFun)
      (A.comp B).toSubmanifold.carrier := fun p hp => by
  obtain ⟨hs, η, hη, hspec⟩ := hcompFun_spec φ ψ h
  obtain ⟨htime, hl, hr⟩ := hspec p hp
  rw [← φ.length_eq]
  rcases le_or_gt p.1 A.length with h' | h'
  · obtain ⟨hm, e⟩ := hl (by linarith)
    rw [hcompFun, if_pos (by rw [htime]; exact h'), e, φ.left_inv hm]
  · obtain ⟨hm, e⟩ := hr (by linarith)
    rw [hcompFun, if_neg (by rw [htime]; exact h'.not_ge), e, add_sub_cancel_right,
      ψ.left_inv hm, sub_add_cancel]

/-- Near either end a concatenation is the bijection of the outer relabelling. -/
theorem exists_collar_hcompFun (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    ∃ δ > 0, ∀ p ∈ (A.comp B).toSubmanifold.carrier,
      (p.1 < δ → hcompFun A.length φ.toFun ψ.toFun p = (p.1, φ.source.toFun p.2)) ∧
        ((A.comp B).length - δ < p.1 →
          hcompFun A.length φ.toFun ψ.toFun p = (p.1, ψ.target.toFun p.2)) := by
  obtain ⟨η, hη, hspec⟩ := (hcompFun_spec φ ψ h).2
  obtain ⟨δ, hδ, hφ⟩ := φ.exists_collar
  obtain ⟨δ', hδ', hψ⟩ := ψ.exists_collar
  have hle : min η (min δ δ') ≤ η ∧ min η (min δ δ') ≤ δ ∧ min η (min δ δ') ≤ δ' :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨min η (min δ δ'), lt_min hη (lt_min hδ hδ'), fun p hp => ⟨fun hp' => ?_, fun hp' => ?_⟩⟩
  · obtain ⟨hm, e⟩ := (hspec p hp).2.1 (by linarith [A.length_nonneg])
    rw [e, (hφ p hm).1 (by linarith)]
  · have hp'' : A.length + B.length - min η (min δ δ') < p.1 := hp'
    obtain ⟨hm, e⟩ := (hspec p hp).2.2 (by linarith [B.length_nonneg])
    rw [e, (hψ _ hm).2 (by simp only [Prod.fst_sub]; linarith)]
    simp

/-- A concatenation keeps time. -/
theorem fst_hcompFun (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    ∀ p ∈ (A.comp B).toSubmanifold.carrier, (hcompFun A.length φ.toFun ψ.toFun p).1 = p.1 :=
  fun p hp => by
    obtain ⟨η, -, hspec⟩ := (hcompFun_spec φ ψ h).2
    exact (hspec p hp).1

/-- The concatenation of matching relabellings. -/
def hcomp (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    (A.comp B).Relabelling (A'.comp B') :=
  ⟨((hcompFun A.length φ.toFun ψ.toFun, hcompFun A'.length φ.invFun ψ.invFun), φ.source, ψ.target),
    (hcompFun_spec φ ψ h).1,
    (hcompFun_spec φ.symm ψ.symm (eqOn_invFun_junction φ ψ h)).1,
    leftInvOn_hcompFun φ ψ h,
    leftInvOn_hcompFun φ.symm ψ.symm (eqOn_invFun_junction φ ψ h),
    fst_hcompFun φ ψ h,
    congr_arg₂ (· + ·) φ.length_eq ψ.length_eq,
    exists_collar_hcompFun φ ψ h⟩

@[simp]
theorem hcomp_toFun (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    (hcomp φ ψ h).toFun = hcompFun A.length φ.toFun ψ.toFun :=
  rfl

@[simp]
theorem hcomp_invFun (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    (hcomp φ ψ h).invFun = hcompFun A'.length φ.invFun ψ.invFun :=
  rfl

@[simp]
theorem hcomp_source (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    (hcomp φ ψ h).source = φ.source :=
  rfl

@[simp]
theorem hcomp_target (φ : A.Relabelling A') (ψ : B.Relabelling B')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    (hcomp φ ψ h).target = ψ.target :=
  rfl

/-- A union of relabellings keeps time. -/
theorem fst_unionMap {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') : ∀ q ∈ (M.disjUnion M').toSubmanifold.carrier,
      (pointTags.prodId.unionMap φ.toFun ψ.toFun q).1 = q.1 := by
  rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · rw [Tagging.unionMap_left]; exact φ.fst_toFun x hx
  · rw [Tagging.unionMap_right]; exact ψ.fst_toFun x hx

/-- Near either end a union of relabellings is the union of their bijections. -/
theorem exists_collar_unionMap {M' : MooreBordism W Z} {N' : MooreBordism W' Z'}
    (φ : M.Relabelling N) (ψ : M'.Relabelling N') :
    ∃ δ > 0, ∀ p ∈ (M.disjUnion M').toSubmanifold.carrier,
      (p.1 < δ → pointTags.prodId.unionMap φ.toFun ψ.toFun p =
          (p.1, (φ.source.disjUnion ψ.source).toFun p.2)) ∧
        ((M.disjUnion M').length - δ < p.1 → pointTags.prodId.unionMap φ.toFun ψ.toFun p =
          (p.1, (φ.target.disjUnion ψ.target).toFun p.2)) := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  obtain ⟨δ', hδ', h'⟩ := ψ.exists_collar
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · rw [Tagging.unionMap_left]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rw [(h x hx).1 (show x.1 < δ from
        (show x.1 < min δ δ' from hq).trans_le (min_le_left _ _))]
      exact Prod.ext rfl (Tagging.unionMap_left pointTags _ _ _).symm
    · have hq' : max M.length M'.length - min δ δ' < x.1 := hq
      rw [(h x hx).2 (by linarith [le_max_left M.length M'.length, min_le_left δ δ'])]
      exact Prod.ext rfl (Tagging.unionMap_left pointTags _ _ _).symm
  · rw [Tagging.unionMap_right]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rw [(h' x hx).1 (show x.1 < δ' from
        (show x.1 < min δ δ' from hq).trans_le (min_le_right _ _))]
      exact Prod.ext rfl (Tagging.unionMap_right pointTags _ _ _).symm
    · have hq' : max M.length M'.length - min δ δ' < x.1 := hq
      rw [(h' x hx).2 (by linarith [le_max_right M.length M'.length, min_le_right δ δ'])]
      exact Prod.ext rfl (Tagging.unionMap_right pointTags _ _ _).symm

/-- The disjoint union of two relabellings. -/
def disjUnion {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') : (M.disjUnion M').Relabelling (N.disjUnion N') :=
  ⟨((pointTags.prodId.unionMap φ.toFun ψ.toFun, pointTags.prodId.unionMap φ.invFun ψ.invFun),
      φ.source.disjUnion ψ.source, φ.target.disjUnion ψ.target),
    (φ.toDiffeo.disjUnion ψ.toDiffeo).isSignedMap_toFun,
    (φ.toDiffeo.disjUnion ψ.toDiffeo).isSignedMap_invFun,
    (φ.toDiffeo.disjUnion ψ.toDiffeo).left_inv,
    (φ.toDiffeo.disjUnion ψ.toDiffeo).right_inv,
    fst_unionMap φ ψ,
    congr_arg₂ max φ.length_eq ψ.length_eq,
    exists_collar_unionMap φ ψ⟩

@[simp]
theorem disjUnion_toFun {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') :
    (φ.disjUnion ψ).toFun = pointTags.prodId.unionMap φ.toFun ψ.toFun :=
  rfl

@[simp]
theorem disjUnion_invFun {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') :
    (φ.disjUnion ψ).invFun = pointTags.prodId.unionMap φ.invFun ψ.invFun :=
  rfl

@[simp]
theorem disjUnion_source {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') :
    (φ.disjUnion ψ).source = φ.source.disjUnion ψ.source :=
  rfl

@[simp]
theorem disjUnion_target {M' : MooreBordism W Z} {N' : MooreBordism W' Z'} (φ : M.Relabelling N)
    (ψ : M'.Relabelling N') :
    (φ.disjUnion ψ).target = φ.target.disjUnion ψ.target :=
  rfl

/-- A bordism read as an equal one. -/
def ofEq {N : MooreBordism X Y} (h : M = N) : M.Relabelling N :=
  ⟨((id, id), .refl X, .refl Y),
    (h ▸ isSignedMap_id _),
    (h ▸ isSignedMap_id _),
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl,
    (h ▸ rfl),
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

@[simp]
theorem ofEq_toFun {N : MooreBordism X Y} (h : M = N) :
    (ofEq h).toFun = id :=
  rfl

@[simp]
theorem ofEq_invFun {N : MooreBordism X Y} (h : M = N) :
    (ofEq h).invFun = id :=
  rfl

@[simp]
theorem ofEq_source {N : MooreBordism X Y} (h : M = N) :
    (ofEq h).source = .refl X :=
  rfl

@[simp]
theorem ofEq_target {N : MooreBordism X Y} (h : M = N) :
    (ofEq h).target = .refl Y :=
  rfl

/-- A point of a composite lies on the first bordism up to its length and on the second after. -/
theorem mem_comp_cases {p : ℝ × BordismAmbient} (hp : p ∈ (A.comp B).toSubmanifold.carrier) :
    (p.1 ≤ A.length → p ∈ A.toSubmanifold.carrier) ∧
      (A.length < p.1 → p - (A.length, 0) ∈ B.toSubmanifold.carrier) := by
  obtain ⟨δ, hδ, hl, hr⟩ := A.comp_agreeOn_left B
  refine ⟨fun h => (hl p ⟨show p.1 < A.length + δ by linarith, trivial⟩).1.1 hp, fun h => ?_⟩
  rw [show p - (A.length, 0) = (p.1 - A.length, p.2) by simp [Prod.ext_iff]]
  exact (B.toSubmanifold.mem_translate _ p).1
    ((hr p ⟨show A.length - δ < p.1 by linarith, trivial⟩).1.1 hp)

/-- Concatenations of relabellings with the same maps have the same map. -/
theorem eqOn_hcomp {φ φ' : A.Relabelling A'} {ψ ψ' : B.Relabelling B'}
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    (h' : EqOn φ'.target.toFun ψ'.source.toFun Y.toSubmanifold.carrier)
    (hφ : EqOn φ.toFun φ'.toFun A.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun ψ'.toFun B.toSubmanifold.carrier) :
    EqOn (φ.hcomp ψ h).toFun (φ'.hcomp ψ' h').toFun (A.comp B).toSubmanifold.carrier := by
  intro p hp
  simp only [hcomp_toFun, hcompFun]
  split_ifs with hc
  · exact hφ ((mem_comp_cases hp).1 hc)
  · rw [hψ ((mem_comp_cases hp).2 (not_le.1 hc))]

/-- Concatenation commutes with composition of relabellings. -/
theorem eqOn_hcomp_trans {A'' : MooreBordism X'' Y''} {B'' : MooreBordism Y'' W}
    (φ : A.Relabelling A') (φ' : A'.Relabelling A'') (ψ : B.Relabelling B')
    (ψ' : B'.Relabelling B'') (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    (h' : EqOn φ'.target.toFun ψ'.source.toFun Y'.toSubmanifold.carrier)
    (h'' : EqOn (φ.trans φ').target.toFun (ψ.trans ψ').source.toFun Y.toSubmanifold.carrier) :
    EqOn ((φ.hcomp ψ h).trans (φ'.hcomp ψ' h')).toFun ((φ.trans φ').hcomp (ψ.trans ψ') h'').toFun
      (A.comp B).toSubmanifold.carrier := by
  intro p hp
  show (φ'.hcomp ψ' h').toFun ((φ.hcomp ψ h).toFun p) = _
  have ht := (φ.hcomp ψ h).fst_toFun p hp
  simp only [hcomp_toFun, hcompFun, trans_toFun, ← φ.length_eq, Function.comp_apply] at ht ⊢
  split_ifs at ht ⊢ with hc h₁ h₁
  · rfl
  · exact absurd (by rw [ht]; exact hc) h₁
  · exact absurd (by rw [ht] at h₁; exact h₁) hc
  · rw [add_sub_cancel_right]

/-- The concatenation of identities is the identity. -/
theorem eqOn_hcomp_refl (A : MooreBordism X Y) (B : MooreBordism Y Z)
    (h : EqOn (Relabelling.refl A).target.toFun (Relabelling.refl B).source.toFun
      Y.toSubmanifold.carrier) :
    EqOn ((Relabelling.refl A).hcomp (Relabelling.refl B) h).toFun id
      (A.comp B).toSubmanifold.carrier := fun p _ => by
  simp [hcomp_toFun, hcompFun]

/-- The two bijections at the ends of a relabelled cylinder of length zero are equal. -/
theorem source_eq_target (e : (MooreBordism.id Y).Relabelling (MooreBordism.id Y')) :
    EqOn e.source.toFun e.target.toFun Y.toSubmanifold.carrier := fun u hu => by
  have hm : ((0, u) : ℝ × BordismAmbient) ∈ (MooreBordism.id Y).toSubmanifold.carrier :=
    ⟨trivial, hu⟩
  simpa using (e.toFun_of_nonpos hm le_rfl).symm.trans (e.toFun_of_length_le hm le_rfl)

/-- A cylinder of length zero in front does not change a relabelling. -/
theorem eqOn_id_hcomp (e : (MooreBordism.id Y).Relabelling (MooreBordism.id Y'))
    (ψ : B.Relabelling B') (h : EqOn e.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    EqOn (e.hcomp ψ h).toFun ψ.toFun ((MooreBordism.id Y).comp B).toSubmanifold.carrier := by
  intro p hp
  simp only [hcomp_toFun, hcompFun]
  have h0 : (MooreBordism.id Y).length = 0 := rfl
  split_ifs with hc
  · have hm := (mem_comp_cases hp).1 hc
    rw [h0] at hc
    rw [e.toFun_of_nonpos hm hc, source_eq_target e hm.2, h hm.2,
      ψ.toFun_of_nonpos ((B.mem_iff_of_neg hc).1.2 hm) hc]
  · simp [h0, Prod.mk_zero_zero]

/-- A cylinder of length zero at the back does not change a relabelling. -/
theorem eqOn_hcomp_id (φ : A.Relabelling A')
    (e : (MooreBordism.id Y).Relabelling (MooreBordism.id Y'))
    (h : EqOn φ.target.toFun e.source.toFun Y.toSubmanifold.carrier) :
    EqOn (φ.hcomp e h).toFun φ.toFun (A.comp (MooreBordism.id Y)).toSubmanifold.carrier := by
  intro p hp
  simp only [hcomp_toFun, hcompFun]
  split_ifs with hc
  · rfl
  · have hm := (mem_comp_cases hp).2 (not_le.1 hc)
    have hu : p.2 ∈ Y.toSubmanifold.carrier := by simpa using hm.2
    rw [φ.toFun_of_length_le ((A.mem_iff_of_length_le (not_le.1 hc).le).1.2 ⟨trivial, hu⟩)
      (not_le.1 hc).le, e.toFun_of_length_le hm (show (0 : ℝ) ≤ p.1 - A.length by
        linarith [not_le.1 hc]), h hu, source_eq_target e hu]
    simp

/-- Concatenation of relabellings is associative. -/
theorem eqOn_hcomp_assoc {C : MooreBordism Z W} {C' : MooreBordism Z' W'} (φ : A.Relabelling A')
    (ψ : B.Relabelling B') (χ : C.Relabelling C')
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    (h' : EqOn ψ.target.toFun χ.source.toFun Z.toSubmanifold.carrier) :
    EqOn ((φ.hcomp ψ h).hcomp χ h').toFun (φ.hcomp (ψ.hcomp χ h') h).toFun
      ((A.comp B).comp C).toSubmanifold.carrier := by
  intro p _
  show hcompFun (A.comp B).length (hcompFun A.length φ.toFun ψ.toFun) χ.toFun p =
    hcompFun A.length φ.toFun (hcompFun B.length ψ.toFun χ.toFun) p
  simp only [hcompFun, Prod.fst_sub]
  have hl : (A.comp B).length = A.length + B.length := rfl
  have hB := B.length_nonneg
  rw [hl]
  split_ifs with h₁ h₂ h₃ h₃ h₄ <;>
    first | rfl | (exfalso; linarith) | simp [add_assoc, sub_sub, add_comm B.length]

/-- The disjoint union of identities is the identity. -/
theorem eqOn_disjUnion_refl (M : MooreBordism X Y) (M' : MooreBordism W Z) :
    EqOn ((Relabelling.refl M).disjUnion (Relabelling.refl M')).toFun id
      (M.disjUnion M').toSubmanifold.carrier := by
  rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · simp [Tagging.unionMap_left]
  · simp [Tagging.unionMap_right]

/-- Where the first summands have equal lengths, disjoint union commutes with concatenation. -/
theorem eqOn_hcomp_disjUnion {V V' : BordismPoints ε} {C : MooreBordism W X''}
    {C' : MooreBordism W' Y''} {D : MooreBordism X'' V} {D' : MooreBordism Y'' V'}
    (φ : A.Relabelling A') (ψ : B.Relabelling B') (α : C.Relabelling C') (β : D.Relabelling D')
    (hl : A.length = C.length)
    (h : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier)
    (h' : EqOn α.target.toFun β.source.toFun X''.toSubmanifold.carrier)
    (h'' : EqOn (φ.disjUnion α).target.toFun (ψ.disjUnion β).source.toFun
      (Y.disjUnion X'').toSubmanifold.carrier) :
    EqOn ((φ.disjUnion α).hcomp (ψ.disjUnion β) h'').toFun
      ((φ.hcomp ψ h).disjUnion (α.hcomp β h')).toFun
      ((A.comp B).disjUnion (C.comp D)).toSubmanifold.carrier := by
  have hlen : (A.disjUnion C).length = A.length :=
    (congrArg (max A.length) hl.symm).trans (max_self _)
  rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · simp only [hcomp_toFun, disjUnion_toFun, hcompFun, Tagging.unionMap_left, hlen]
    by_cases hc : x.1 ≤ A.length
    · rw [if_pos (show (pointTags.prodId.left.toFun x).1 ≤ A.length from hc), if_pos hc]
    · rw [if_neg (show ¬ (pointTags.prodId.left.toFun x).1 ≤ A.length from hc), if_neg hc,
        show pointTags.prodId.left.toFun x - (A.length, 0) =
          pointTags.prodId.left.toFun (x - (A.length, 0)) by simp [Tagging.prodId],
        Tagging.unionMap_left]
      simp [Tagging.prodId]
  · simp only [hcomp_toFun, disjUnion_toFun, hcompFun, Tagging.unionMap_right, hlen, ← hl]
    by_cases hc : x.1 ≤ A.length
    · rw [if_pos (show (pointTags.prodId.right.toFun x).1 ≤ A.length from hc), if_pos hc]
    · rw [if_neg (show ¬ (pointTags.prodId.right.toFun x).1 ≤ A.length from hc), if_neg hc,
        show pointTags.prodId.right.toFun x - (A.length, 0) =
          pointTags.prodId.right.toFun (x - (A.length, 0)) by simp [Tagging.prodId],
        Tagging.unionMap_right]
      simp [Tagging.prodId]

end Relabelling

end MooreBordism

end Canon
