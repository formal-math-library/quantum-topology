import Canon.Published2.PrincipalPart
import Canon.LambdaLattice.PrincipalGraph.Sanity
import Canon.PrincipalGraph.Pointed.Sanity

/-!
# Tests for the principal part of the Bratteli diagram of a tower

The old part of a level contains the Jones projection, and in a Markov tower it is the span of the
products `x * e n * y` with `x` and `y` one level lower, the form of the basic construction. Two
minimal projections give the same new vertex exactly when they are equivalent, the level zero has
one vertex, and the number of edges can be read off any representatives.

For the tower `A 0 0 ⊆ A 0 1 ⊆ ⋯` of a λ-lattice the graph is the principal graph of the λ-lattice.
So the tower of index two has the graph `A₃`, the tower of the tensor powers of the algebra of
`n × n` matrices has two vertices joined by `n` edges, and the Temperley-Lieb tower of modulus
`n ≥ 2` has the half-line.
-/

namespace Published2.PrincipalPart

open LambdaLattice Module

section Tower

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {M : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄}

/-- The Jones projection `e (n + 1)` lies in the old part of the level `n + 2`. -/
theorem jones_mem_oldPart (n : ℕ) : e (n + 1) ∈ oldPart M e (n + 2) :=
  Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩

/-- The levels zero and one are new. -/
theorem oldPart_eq_bot {n : ℕ} (h : n ≤ 1) : oldPart M e n = ⊥ := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  all_goals rfl

/-- The old part is an ideal of its level. -/
theorem mul_mul_mem_oldPart {n : ℕ} {a x y : 𝔄} (ha : a ∈ oldPart M e n) (hx : x ∈ M n)
    (hy : y ∈ M n) : x * a * y ∈ oldPart M e n := by
  match n with
  | 0 | 1 =>
    have h : a = 0 := ha
    rw [h, mul_zero, zero_mul]
    exact zero_mem _
  | n + 2 =>
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, hu, v, hv, rfl⟩ := ha
      exact Submodule.subset_span ⟨x * u, mul_mem hx hu, v * y, mul_mem hv hy, by
        simp only [mul_assoc]⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- **The basic construction.** In a Markov tower, where `M (n + 2) * e (n + 1)` is
`M (n + 1) * e (n + 1)`, the old part of the level `n + 2` is the span of the products
`x * e (n + 1) * y` with `x` and `y` in `M (n + 1)`. -/
theorem oldPart_eq_span (n : ℕ) (hM : M (n + 1) ≤ M (n + 2)) (he : star (e (n + 1)) = e (n + 1))
    (hpull : ∀ x ∈ M (n + 2), ∃ y ∈ M (n + 1), x * e (n + 1) = y * e (n + 1))
    (hidem : e (n + 1) * e (n + 1) = e (n + 1)) :
    oldPart M e (n + 2) =
      Submodule.span ℂ {a | ∃ x ∈ M (n + 1), ∃ y ∈ M (n + 1), a = x * e (n + 1) * y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨u, hu, hxu⟩ := hpull x hx
    obtain ⟨v, hv, hyv⟩ := hpull (star y) (star_mem hy)
    have hyv' : e (n + 1) * y = e (n + 1) * star v := by
      simpa only [star_mul, star_star, he] using congrArg star hyv
    exact Submodule.subset_span ⟨u, hu, star v, star_mem hv, by
      rw [← hidem, ← mul_assoc x, hxu, mul_assoc (u * _), hyv', ← mul_assoc, mul_assoc u]⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hM hx, y, hM hy, rfl⟩

/-- The representative chosen for the class of a minimal projection is equivalent to it. -/
theorem projectionEquiv_out (n : ℕ)
    (p : {p : 𝔄 // IsMinimalProjection (M n) p ∧ p ∉ oldPart M e n}) :
    ProjectionEquiv (M n) p.1 (Quot.out (Quot.mk (fun p q : {p : 𝔄 // IsMinimalProjection (M n) p ∧
      p ∉ oldPart M e n} => ProjectionEquiv (M n) p.1 q.1) p)).1 := by
  have key : Relation.EqvGen (fun p q : {p : 𝔄 // IsMinimalProjection (M n) p ∧
      p ∉ oldPart M e n} => ProjectionEquiv (M n) p.1 q.1) ≤
        fun p q => ProjectionEquiv (M n) p.1 q.1 := by
    intro x y hxy
    induction hxy with
    | rel _ _ h => exact h
    | refl x => exact .refl _ x.2.1.1 x.2.1.2.1
    | symm _ _ _ ih => exact ih.symm
    | trans x _ z _ _ ih₁ ih₂ =>
      exact ih₁.trans x.2.1.2.1.isIdempotentElem z.2.1.2.1.isIdempotentElem ih₂
  exact key _ _ (Quot.eqvGen_exact (Quot.out_eq _).symm)

/-- Two minimal projections of `M n` outside the old part give the same new vertex exactly when they
are equivalent. -/
theorem newVertex_eq_iff (n : ℕ)
    (p q : {p : 𝔄 // IsMinimalProjection (M n) p ∧ p ∉ oldPart M e n}) :
    (⟨n, Quot.mk _ p⟩ : NewVertex M e) = ⟨n, Quot.mk _ q⟩ ↔ ProjectionEquiv (M n) p.1 q.1 := by
  refine ⟨fun h => ?_, fun h => congrArg (Sigma.mk n) (Quot.sound h)⟩
  have h' := projectionEquiv_out n p
  rw [eq_of_heq (Sigma.mk.inj h).2] at h'
  exact h'.trans p.2.1.2.1.isIdempotentElem q.2.1.2.1.isIdempotentElem
    (projectionEquiv_out n q).symm

/-- Multiplication by partial isometries carries `p * B * q` into `p' * B * q'`. -/
theorem mul_mul_star_mem {B : StarSubalgebra ℂ 𝔄} {v w x : 𝔄} (hv : v ∈ B) (hw : w ∈ B)
    (hx : x ∈ B.toSubalgebra.toSubmodule.map
      ((LinearMap.mulLeft ℂ (star v * v)).comp (LinearMap.mulRight ℂ (star w * w)))) :
    v * (x * star w) ∈ B.toSubalgebra.toSubmodule.map
      ((LinearMap.mulLeft ℂ (v * star v)).comp (LinearMap.mulRight ℂ (w * star w))) := by
  obtain ⟨a, ha, rfl⟩ := hx
  have ha' : a ∈ B := ha
  refine ⟨v * a * star w, show v * a * star w ∈ B from mul_mem (mul_mem hv ha') (star_mem hw), ?_⟩
  simp [mul_assoc]

/-- The multiplicity depends on the classes of the two projections alone. -/
theorem multiplicity_congr {B : StarSubalgebra ℂ 𝔄} {p p' q q' : 𝔄} (hp : IsIdempotentElem p)
    (hp' : IsIdempotentElem p') (hq : IsIdempotentElem q) (hq' : IsIdempotentElem q')
    (h : ProjectionEquiv B p p') (h' : ProjectionEquiv B q q') :
    multiplicity B p q = multiplicity B p' q' := by
  have fixed : ∀ a b : 𝔄, IsIdempotentElem a → IsIdempotentElem b →
      ∀ x ∈ B.toSubalgebra.toSubmodule.map
        ((LinearMap.mulLeft ℂ a).comp (LinearMap.mulRight ℂ b)), a * (x * b) = x := by
    rintro a b ha hb _ ⟨y, -, rfl⟩
    show a * (a * (y * b) * b) = a * (y * b)
    rw [mul_assoc a (y * b) b, mul_assoc y b b, hb.eq, ← mul_assoc a a, ha.eq]
  obtain ⟨v, hv, rfl, rfl⟩ := h
  obtain ⟨w, hw, rfl, rfl⟩ := h'
  refine (LinearEquiv.ofLinearMap
    (((LinearMap.mulLeft ℂ v).comp (LinearMap.mulRight ℂ (star w))).restrict
      fun x hx => mul_mul_star_mem hv hw hx)
    (((LinearMap.mulLeft ℂ (star v)).comp (LinearMap.mulRight ℂ w)).restrict fun x hx => by
      have := mul_mul_star_mem (star_mem hv) (star_mem hw) (x := x) (by rwa [star_star, star_star])
      rwa [star_star, star_star] at this) ?_ ?_).finrank_eq
  · ext ⟨x, hx⟩
    show v * (star v * (x * w) * star w) = x
    simpa only [mul_assoc] using fixed _ _ hp' hq' x hx
  · ext ⟨x, hx⟩
    show star v * (v * (x * star w) * w) = x
    simpa only [mul_assoc] using fixed _ _ hp hq x hx

/-- The simple summand of a minimal projection occurs once in itself. -/
theorem multiplicity_eq_one {B : StarSubalgebra ℂ 𝔄} {p q : 𝔄} (hp : IsMinimalProjection B p)
    (hq : IsIdempotentElem q) (h : ProjectionEquiv B p q) : multiplicity B p q = 1 := by
  have hpp := hp.2.1.isIdempotentElem
  have key : B.toSubalgebra.toSubmodule.map
      ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ p)) = Submodule.span ℂ {p} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨p, hp.1, by simp [hpp.eq]⟩)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := hp.2.2.2 x hx
    exact Submodule.mem_span_singleton.2 ⟨c, by simp [← hc, mul_assoc]⟩
  rw [← multiplicity_congr hpp hpp hpp hq (.refl B hp.1 hp.2.1) h, multiplicity, key,
    finrank_span_singleton hp.2.2.1]

variable [Nontrivial 𝔄]

/-- The number of edges between two new vertices of consecutive levels is the multiplicity of one in
the other, whichever minimal projections are taken. -/
theorem adj_mk (hM : Monotone M) (h : M 0 = ⊥) (n : ℕ)
    (p : {p : 𝔄 // IsMinimalProjection (M n) p ∧ p ∉ oldPart M e n})
    (q : {q : 𝔄 // IsMinimalProjection (M (n + 1)) q ∧ q ∉ oldPart M e (n + 1)}) :
    (principalGraph M e h).adj ⟨n, Quot.mk _ p⟩ ⟨n + 1, Quot.mk _ q⟩ =
      multiplicity (M (n + 1)) p.1 q.1 := by
  have key : ∀ (p' : {p : 𝔄 // IsMinimalProjection (M n) p ∧ p ∉ oldPart M e n})
      (q' : {q : 𝔄 // IsMinimalProjection (M (n + 1)) q ∧ q ∉ oldPart M e (n + 1)}),
      ProjectionEquiv (M n) p.1 p'.1 → ProjectionEquiv (M (n + 1)) q.1 q'.1 →
      multiplicity (M (n + 1)) p'.1 q'.1 = multiplicity (M (n + 1)) p.1 q.1 := by
    rintro p' q' ⟨v, hv, h₁, h₂⟩ hq
    exact (multiplicity_congr p.2.1.2.1.isIdempotentElem p'.2.1.2.1.isIdempotentElem
      q.2.1.2.1.isIdempotentElem q'.2.1.2.1.isIdempotentElem ⟨v, hM n.le_succ hv, h₁, h₂⟩ hq).symm
  exact (if_pos rfl).trans (key _ _ (projectionEquiv_out n p) (projectionEquiv_out (n + 1) q))

/-- Vertices whose levels are not consecutive are not joined. -/
theorem adj_eq_zero (h : M 0 = ⊥) (v w : NewVertex M e) (h₁ : w.1 ≠ v.1 + 1) (h₂ : v.1 ≠ w.1 + 1) :
    (principalGraph M e h).adj v w = 0 :=
  (if_neg h₁).trans (if_neg h₂)

/-- The base vertex is the only vertex of the level zero. -/
theorem eq_base (h : M 0 = ⊥) (v : NewVertex M e) :
    v = (principalGraph M e h).base ↔ v.1 = 0 := by
  refine ⟨congrArg Sigma.fst, fun hv => ?_⟩
  obtain ⟨n, a⟩ := v
  obtain rfl : n = 0 := hv
  induction a using Quot.ind with
  | _ p =>
    refine congrArg (fun q => (⟨0, Quot.mk _ q⟩ : NewVertex M e)) (Subtype.ext ?_)
    obtain ⟨c, hc⟩ : ∃ c, algebraMap ℂ 𝔄 c = p.1 := StarSubalgebra.mem_bot.1 (h ▸ p.2.1.1)
    have hp := p.2.1.2.1.isIdempotentElem
    have h0 := p.2.1.2.2.1
    rw [← hc] at hp h0 ⊢
    have hcc : c * c = c := (algebraMap ℂ 𝔄).injective (by rw [map_mul]; exact hp)
    obtain rfl | rfl := IsIdempotentElem.iff_eq_zero_or_one.1 hcc
    · exact absurd (map_zero _) h0
    · exact map_one _

end Tower

section Lattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The old parts of the tower `A 0 0 ⊆ A 0 1 ⊆ ⋯` of a λ-lattice. -/
theorem oldPart_eq_basicIdeal (L : LambdaLattice 𝔄) (n : ℕ) :
    oldPart (L.alg 0) L.e n = L.basicIdeal n := by
  match n with
  | 0 | 1 =>
    refine (Submodule.span_eq_bot.2 ?_).symm
    rintro _ ⟨x, -, y, -, rfl⟩
    simp [L.e_zero]
  | n + 2 => rfl

/-- **The principal graph of a λ-lattice** is that of the tower `A 0 0 ⊆ A 0 1 ⊆ ⋯`. -/
theorem principalGraph_isomorphic [Nontrivial 𝔄] (L : LambdaLattice 𝔄) :
    (principalGraph (L.alg 0) L.e (L.alg_eq_bot 0 0 le_rfl)).Isomorphic L.principalGraph := by
  have key : ∀ (n : ℕ) (p : 𝔄), IsMinimalProjection (L.alg 0 n) p ∧ p ∉ oldPart (L.alg 0) L.e n ↔
      IsMinimalProjection (L.alg 0 n) p ∧ p ∉ L.basicIdeal n := fun n p => by
    rw [oldPart_eq_basicIdeal]
  refine ⟨Equiv.sigmaCongrRight fun n => Quot.congr (Equiv.subtypeEquivRight (key n))
    fun _ _ => Iff.rfl, rfl, ?_⟩
  have hM : Monotone (L.alg 0) := fun m n h => L.alg_mono 0 m 0 n le_rfl h
  have step : ∀ (n : ℕ) p q, L.principalGraph.adj ⟨n, Quot.mk _ (Equiv.subtypeEquivRight (key n) p)⟩
      ⟨n + 1, Quot.mk _ (Equiv.subtypeEquivRight (key (n + 1)) q)⟩ =
      (principalGraph (L.alg 0) L.e (L.alg_eq_bot 0 0 le_rfl)).adj ⟨n, Quot.mk _ p⟩
        ⟨n + 1, Quot.mk _ q⟩ := fun n p q => by
    rw [adj_mk hM, L.principalGraph_adj_mk]
    rfl
  rintro ⟨k, a⟩ ⟨l, b⟩
  induction a using Quot.ind with
  | _ p =>
    induction b using Quot.ind with
    | _ q =>
      by_cases h₁ : l = k + 1
      · subst h₁
        exact step k p q
      · by_cases h₂ : k = l + 1
        · subst h₂
          exact (PointedGraph.adj_comm _ _ _).trans <|
            (step l q p).trans (PointedGraph.adj_comm _ _ _)
        · exact (L.principalGraph_adj_eq_zero _ _ h₁ h₂).trans (adj_eq_zero _ _ _ h₁ h₂).symm

/-- The algebra around a λ-lattice is not zero. -/
theorem nontrivial (L : LambdaLattice 𝔄) : Nontrivial 𝔄 :=
  nontrivial_of_ne 1 0 L.isMinimalProjection_one.1.2.2.1

instance : Nontrivial IndexTwoAlg :=
  nontrivial indexTwo

/-- The tower of index two has the graph `A₃`, three vertices on a line, pointed at an end. -/
theorem indexTwo_isomorphic :
    (principalGraph (indexTwo.alg 0) indexTwo.e (indexTwo.alg_eq_bot 0 0 le_rfl)).Isomorphic
      ({ adj := fun v w => if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0
         adj_comm := fun _ _ => if_congr or_comm rfl rfl
         base := 0 } : PointedGraph (Fin 3)) :=
  PointedGraph.isomorphic_trans (principalGraph_isomorphic _) indexTwo_principalGraph_isomorphic

variable (n : ℕ) [NeZero n]

instance : Nontrivial (TensorTower n) :=
  nontrivial (tensorLattice n)

/-- The tower of the algebras of `n × n` matrices, with all the tensor powers of them, has two
vertices, joined by `n` edges. -/
theorem tensorLattice_isomorphic :
    (principalGraph ((tensorLattice n).alg 0) (tensorLattice n).e
      ((tensorLattice n).alg_eq_bot 0 0 le_rfl)).Isomorphic
      ({ adj := fun v w => if v = w then 0 else n
         adj_comm := fun _ _ => if_congr eq_comm rfl rfl
         base := 0 } : PointedGraph (Fin 2)) :=
  PointedGraph.isomorphic_trans (principalGraph_isomorphic _)
    (tensorLattice_principalGraph_isomorphic n)

instance : Nontrivial (TensorTower.tlTop n) :=
  nontrivial (temperleyLieb n)

/-- The Temperley-Lieb tower of modulus `n ≥ 2` has the half-line `A_∞`. -/
theorem temperleyLieb_isomorphic (hn : 2 ≤ n) :
    (principalGraph ((temperleyLieb n).alg 0) (temperleyLieb n).e
      ((temperleyLieb n).alg_eq_bot 0 0 le_rfl)).Isomorphic
      ({ adj := fun v w => if v + 1 = w ∨ w + 1 = v then 1 else 0
         adj_comm := fun _ _ => if_congr or_comm rfl rfl
         base := 0 } : PointedGraph ℕ) :=
  PointedGraph.isomorphic_trans (principalGraph_isomorphic _)
    (temperleyLieb_principalGraph_isomorphic n hn)

end Lattice

end Published2.PrincipalPart
