/-
Tests for the cup product of simplicial cochains.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Published2.SimplicialCup.Basic
import Canon.Published2.Topology.SimplicialCohomology.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for the cup product of simplicial cochains

* The values of products on simplices, the links with the cup product of cochains on the nerve of
  the ordered set of vertices and of singular cochains, and the Leibniz rule.
* The pairing with a cycle vanishes on a coboundary and a cocycle, so it is a pairing of classes.
* The torus with seven vertices: two cocycles with the products `1` and `-1` in the two orders.
* The complex projective plane with nine vertices: a cocycle of square `1`.
-/

namespace Published2.SimplicialCup.Sanity

open CategoryTheory Simplicial Opposite AlgebraicTopology Published2.SimplicialCohomology
open Published2.SimplicialCohomology.Tests

universe u v v' v'' w

section General

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B] {C : Type v''} [AddCommGroup C] [Module R C]

/-- Value. The vertices of a face are the vertices of the simplex at the given positions. -/
theorem vertex_face {k n : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (s : K.Simplex n)
    (i : Fin (k + 1)) : (face j s).vertex i = s.vertex (j i) :=
  Finset.orderEmbOfFin_eq_of_strictMono _
    (fun x => Finset.mem_map_of_mem (j.trans s.vertex).toEmbedding (Finset.mem_univ x))
    (s.vertex.strictMono.comp j.strictMono) i

/-- A simplex is determined by the list of its vertices. -/
theorem simplex_ext {n : ℕ} {s t : K.Simplex n} (h : ∀ i, s.vertex i = t.vertex i) : s = t :=
  AbstractSimplicialComplex.Simplex.ext (Finset.coe_injective (by
    rw [← Finset.range_orderEmbOfFin s.vertices s.card_eq,
      ← Finset.range_orderEmbOfFin t.vertices t.card_eq]
    exact congrArg Set.range (funext h)))

/-- The face on the first `p + 1` vertices. -/
abbrev front {p q : ℕ} (s : K.Simplex (p + q)) : K.Simplex p :=
  face (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right p q))) s

/-- The face on the last `q + 1` vertices. -/
abbrev back {p q : ℕ} (s : K.Simplex (p + q)) : K.Simplex q :=
  face (k := q) (n := p + q) (Fin.natAddOrderEmb p) s

theorem vertex_front {p q : ℕ} (s : K.Simplex (p + q)) (i : Fin (p + 1)) :
    (front s).vertex i = s.vertex ((frontFace p (p + q)).toOrderHom i) := by
  refine (vertex_face _ s i).trans (congrArg s.vertex (Fin.ext ?_))
  have hi : i.val < p + 1 := i.isLt
  exact (min_eq_left (by omega)).symm

theorem vertex_back {p q : ℕ} (s : K.Simplex (p + q)) (i : Fin (q + 1)) :
    (back s).vertex i = s.vertex ((backFace q (p + q)).toOrderHom i) := by
  refine (vertex_face (k := q) (n := p + q) _ s i).trans (congrArg s.vertex (Fin.ext ?_))
  have hi : i.val < q + 1 := i.isLt
  change p + i.val = p + q - (q - i.val)
  omega

/-- Value. The cup product multiplies the value on the first `p + 1` vertices by the value on the
last `q + 1` vertices. -/
theorem value_cup (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (φ : (K.simplicialChainComplex R).X p →ₗ[R] A) (ψ : (K.simplicialChainComplex R).X q →ₗ[R] B)
    (s : K.Simplex (p + q)) (t : K.Simplex p) (t' : K.Simplex q)
    (ht : ∀ i, t.vertex i = s.vertex (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right p q)) i))
    (ht' : ∀ i, t'.vertex i = s.vertex (Fin.natAdd p i)) :
    value K R C (cup m p q φ ψ) s = m (value K R A φ t) (value K R B ψ t') := by
  have h₁ : t = front s := simplex_ext fun i =>
    (ht i).trans (vertex_face (Fin.castLEOrderEmb _) s i).symm
  have h₂ : t' = back s := simplex_ext fun i =>
    (ht' i).trans (vertex_face (k := q) (n := p + q) (Fin.natAddOrderEmb p) s i).symm
  subst h₁ h₂
  exact (Finsupp.linearCombination_single R 1 s).trans (one_smul R _)

/-- The simplex of the nerve of the ordered set of vertices given by the increasing list of the
vertices of a simplex. -/
def nerveSimplex {n : ℕ} (s : K.Simplex n) : (nerve V) _⦋n⦌ :=
  s.vertex.monotone.functor

/-- Simplices of the nerve are equal when they have the same vertices. -/
theorem nerve_ext {n : ℕ} {x y : (nerve V) _⦋n⦌} (h : ∀ i, x.obj i = y.obj i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The faces of a simplex are those of its simplex in the nerve. -/
theorem δ_nerveSimplex {n : ℕ} (s : K.Simplex (n + 1)) (i : Fin (n + 2)) :
    (nerve V).δ i (nerveSimplex s) = nerveSimplex (s.deleteVertex i) :=
  nerve_ext fun j => (Finset.orderEmbOfFin_erase s.vertices s.card_eq i _ j).symm

/-- Link. If two simplicial cochains are the restrictions of cochains of the nerve of the ordered
set of vertices, their cup product is the restriction of the cup product on the nerve. -/
theorem value_cup_eq_cochainCup (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (K.simplicialChainComplex R).X p →ₗ[R] A} {ψ : (K.simplicialChainComplex R).X q →ₗ[R] B}
    {f : (nerve V) _⦋p⦌ → A} {g : (nerve V) _⦋q⦌ → B}
    (hf : ∀ t, value K R A φ t = f (nerveSimplex t))
    (hg : ∀ t, value K R B ψ t = g (nerveSimplex t)) (s : K.Simplex (p + q)) :
    value K R C (cup m p q φ ψ) s = cochainCup m p q f g (nerveSimplex s) := by
  rw [value_cup m φ ψ s (front s) (back s) (vertex_face _ s)
    (vertex_face (k := q) (n := p + q) _ s), hf, hg]
  exact congrArg₂ (fun x y => m (f x) (g y)) (nerve_ext (vertex_front s))
    (nerve_ext (vertex_back s))

/-- Every simplicial cochain is the restriction of a cochain of the nerve. -/
theorem exists_nerve (n : ℕ) (φ : (K.simplicialChainComplex R).X n →ₗ[R] A) :
    ∃ f : (nerve V) _⦋n⦌ → A, ∀ t, value K R A φ t = f (nerveSimplex t) := by
  have h : Function.Injective (nerveSimplex : K.Simplex n → (nerve V) _⦋n⦌) := fun s t h =>
    simplex_ext fun i => congrArg (fun x => x.obj i) h
  exact ⟨Function.extend nerveSimplex (value K R A φ) 0, fun t => (h.extend_apply _ _ t).symm⟩

/-- Property (the Leibniz rule). The coboundary of `φ ∪ ψ` is `δφ ∪ ψ + (-1) ^ p • φ ∪ δψ`, on
every `(p + q + 1)`-simplex `s`, called `s'` when it is read as a `((p + 1) + q)`-simplex. -/
theorem value_coboundary_cup (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (φ : (K.simplicialChainComplex R).X p →ₗ[R] A) (ψ : (K.simplicialChainComplex R).X q →ₗ[R] B)
    (s : K.Simplex (p + q + 1)) (s' : K.Simplex (p + 1 + q)) (hs : s'.vertices = s.vertices) :
    value K R C (coboundary K R C (p + q) (cup m p q φ ψ)) s =
      value K R C (cup m (p + 1) q (coboundary K R A p φ) ψ) s' +
        (-1 : ℤ) ^ p • value K R C (cup m p (q + 1) φ (coboundary K R B q ψ)) s := by
  obtain ⟨f, hf⟩ := exists_nerve p φ
  obtain ⟨g, hg⟩ := exists_nerve q ψ
  have hdf : ∀ t, value K R A (coboundary K R A p φ) t =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • f ((nerve V).δ i (nerveSimplex t)) := fun t => by
    simp only [value_coboundary, hf, δ_nerveSimplex]
  have hdg : ∀ t, value K R B (coboundary K R B q ψ) t =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • g ((nerve V).δ i (nerveSimplex t)) := fun t => by
    simp only [value_coboundary, hg, δ_nerveSimplex]
  have hcast : ∀ (n : ℕ) (h : p + q + 1 = n) (t : K.Simplex n), t.vertices = s.vertices →
      cast (congrArg (fun k => (nerve V) _⦋k⦌) h) (nerveSimplex s) = nerveSimplex t := by
    rintro _ rfl t ht
    rw [AbstractSimplicialComplex.Simplex.ext ht]
    rfl
  rw [value_coboundary, value_cup_eq_cochainCup m
      (f := fun t => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • f ((nerve V).δ i t)) hdf hg,
    value_cup_eq_cochainCup (q := q + 1) m hf
      (g := fun t => ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • g ((nerve V).δ i t)) hdg s,
    ← hcast _ (Nat.add_right_comm p q 1) s' hs, ← cochainCup_leibniz]
  exact Finset.sum_congr rfl fun i _ => by
    rw [value_cup_eq_cochainCup m hf hg, δ_nerveSimplex]

/-- Value. The pairing is the value of the cup product on the chain. On a simplex with a coefficient
it is the coefficient times the value on the first `p + 1` vertices times the value on the last
`q + 1` vertices. -/
theorem cupPairing_single {p q : ℕ} (s : K.Simplex (p + q)) (r : R)
    (φ : (K.simplicialChainComplex R).X p →ₗ[R] R) (ψ : (K.simplicialChainComplex R).X q →ₗ[R] R) :
    cupPairing p q (Finsupp.single s r : K.Simplex (p + q) →₀ R) φ ψ =
      r * (value K R R φ (front s) * value K R R ψ (back s)) :=
  Finsupp.linearCombination_single R r s

/-- Link. Map the vertices of the complex to a real vector space `E`, and this space to a space `X`.
The values of two singular cochains of `X` on the affine simplices over the simplices of the complex
are simplicial cochains. They pair on a simplicial chain to the value of the cup product of the
singular cochains on the chain of its affine simplices. -/
theorem cupPairing_affineSimplex {X : Type v} [TopologicalSpace X] {E : Type v'} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X))
    (x : V → E) {p q : ℕ} (f : singularCochain X R p) (f' : singularCochain X R q)
    (z : K.Simplex (p + q) →₀ R) :
    cupPairing p q z (ofValues K R R fun s => f (SingularSimplex.affineSimplex g (x ∘ s.vertex)))
        (ofValues K R R fun s => f' (SingularSimplex.affineSimplex g (x ∘ s.vertex))) =
      Finsupp.linearCombination R (cochainCup (LinearMap.mul R R) p q f f')
        (z.mapDomain fun s => SingularSimplex.affineSimplex g (x ∘ s.vertex)) := by
  rw [Finsupp.linearCombination_mapDomain]
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination R) (funext fun s => ?_)) z
  rw [Function.comp_apply, cochainCup_apply, SingularSimplex.map_affineSimplex,
    SingularSimplex.map_affineSimplex]
  exact (congrArg₂ (fun a b : R => a * b) (value_ofValues R _ (front s))
    (value_ofValues R _ (back s))).trans (congrArg₂ (fun a b => f (SingularSimplex.affineSimplex g
      a) * f' (SingularSimplex.affineSimplex g b)) (funext fun i => congrArg x (vertex_front s i))
        (funext fun i => congrArg x (vertex_back s i)))

/-- Value. On the triangle `⟨0, 1, 2⟩` let `φ` send an edge to the number of its larger vertex, and
let `ψ` be constant with value `1`. Then `φ ∪ ψ` has the value `1` on the triangle, from the edge
`⟨0, 1⟩`, and `ψ ∪ φ` has the value `2`, from the edge `⟨1, 2⟩`. -/
theorem cupPairing_triangle :
    cupPairing (K := (⊤ : AbstractSimplicialComplex (Fin 3))) (R := ℤ) 1 1
        (Finsupp.single ⟨Finset.univ, Finset.univ_nonempty, rfl⟩ (1 : ℤ))
        (Finsupp.linearCombination ℤ fun e => ((e.vertex 1 : ℕ) : ℤ))
        (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) = 1 ∧
      cupPairing (K := (⊤ : AbstractSimplicialComplex (Fin 3))) (R := ℤ) 1 1
        (Finsupp.single ⟨Finset.univ, Finset.univ_nonempty, rfl⟩ (1 : ℤ))
        (Finsupp.linearCombination ℤ fun _ => (1 : ℤ))
        (Finsupp.linearCombination ℤ fun e => ((e.vertex 1 : ℕ) : ℤ)) = 2 := by
  let s : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex (1 + 1) :=
    ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
  have hs : ∀ i, s.vertex i = i := fun i =>
    Finset.orderEmbOfFin_eq_of_strictMono s.card_eq (fun _ => Finset.mem_univ _) strictMono_id i
  have h₁ : (front s).vertex 1 = 1 := (vertex_face _ s 1).trans (hs _)
  have h₂ : (back (p := 1) (q := 1) s).vertex 1 = 2 :=
    (vertex_face (k := 1) (n := 1 + 1) _ s 1).trans (hs _)
  have hv : ∀ (c : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 1 → ℤ) e,
      value _ ℤ ℤ (Finsupp.linearCombination ℤ c) e = c e := fun c e =>
    (Finsupp.linearCombination_single ℤ 1 e).trans (one_smul ℤ _)
  constructor
  · refine (cupPairing_single s 1 _ _).trans ((congrArg₂ (fun x y => 1 * (x * y)) (hv _ _)
      (hv _ _)).trans ?_)
    rw [h₁]
    rfl
  · refine (cupPairing_single s 1 _ _).trans ((congrArg₂ (fun x y => 1 * (x * y)) (hv _ _)
      (hv _ _)).trans ?_)
    rw [h₂]
    rfl

/-- Value. On a point the form in degree `0` takes the value `1`, at the constant function `1`. -/
theorem cupForm_point : ∃ φ : cocycles (⊤ : AbstractSimplicialComplex (Fin 1)) ℤ ℤ 0,
    cupForm 0 (Finsupp.single ⟨Finset.univ, Finset.univ_nonempty, rfl⟩ (1 : ℤ)) φ = 1 := by
  refine ⟨⟨Finsupp.linearCombination ℤ fun _ => (1 : ℤ), ext_value ℤ fun s => ?_⟩,
    (cupPairing_single (p := 0) (q := 0) _ 1 _ _).trans ?_⟩
  · exact absurd (s.card_eq.symm.trans_le (Finset.card_le_univ s.vertices)) (by decide)
  · have hv : ∀ e : (⊤ : AbstractSimplicialComplex (Fin 1)).Simplex 0,
        value _ ℤ ℤ (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) e = 1 := fun e =>
      (Finsupp.linearCombination_single ℤ 1 e).trans (one_smul ℤ _)
    exact congrArg₂ (fun x y => 1 * (x * y)) (hv _) (hv _)

/-- A cochain whose values are those of a coboundary vanishes on cycles. -/
theorem apply_eq_zero_of_value_eq {k n : ℕ} (h : k + 1 = n)
    (φ : (K.simplicialChainComplex R).X k →ₗ[R] A) (F : (K.simplicialChainComplex R).X n →ₗ[R] A)
    (hF : ∀ (s : K.Simplex (k + 1)) (s' : K.Simplex n), s'.vertices = s.vertices →
      value K R A F s' = value K R A (coboundary K R A k φ) s)
    (z : (K.simplicialChainComplex R).X n)
    (hz : ((K.simplicialChainComplex R).d n k).hom z = 0) : F z = 0 := by
  subst h
  rw [ext_value R fun s => hF s s rfl]
  exact (congrArg φ hz).trans (map_zero φ)

/-- Property. The product of a coboundary and a cocycle vanishes on every cycle. -/
theorem cupPairing_coboundary_left {p q : ℕ} (z : (K.simplicialChainComplex R).X (p + 1 + q))
    (hz : ((K.simplicialChainComplex R).d (p + 1 + q) (p + q)).hom z = 0)
    (φ : (K.simplicialChainComplex R).X p →ₗ[R] R) {ψ : (K.simplicialChainComplex R).X q →ₗ[R] R}
    (hψ : ψ ∈ cocycles K R R q) : cupPairing (p + 1) q z (coboundary K R R p φ) ψ = 0 := by
  refine apply_eq_zero_of_value_eq (Nat.add_right_comm p q 1) (cup (LinearMap.mul R R) p q φ ψ)
    (cup (LinearMap.mul R R) (p + 1) q (coboundary K R R p φ) ψ) (fun s s' hs => ?_) z hz
  rw [value_coboundary_cup _ φ ψ s s' hs, show coboundary K R R q ψ = 0 from hψ, map_zero]
  exact ((congrArg (_ + ·) (smul_zero _)).trans (add_zero _)).symm

/-- Property. The product of a cocycle and a coboundary vanishes on every cycle. -/
theorem cupPairing_coboundary_right {p q : ℕ} (z : (K.simplicialChainComplex R).X (p + q + 1))
    (hz : ((K.simplicialChainComplex R).d (p + q + 1) (p + q)).hom z = 0)
    {φ : (K.simplicialChainComplex R).X p →ₗ[R] R} (hφ : φ ∈ cocycles K R R p)
    (ψ : (K.simplicialChainComplex R).X q →ₗ[R] R) :
    cupPairing p (q + 1) z φ (coboundary K R R q ψ) = 0 := by
  refine apply_eq_zero_of_value_eq rfl ((-1 : R) ^ p • cup (LinearMap.mul R R) p q φ ψ)
    (cup (LinearMap.mul R R) p (q + 1) φ (coboundary K R R q ψ)) (fun s s' hs => ?_) z hz
  obtain rfl := AbstractSimplicialComplex.Simplex.ext hs
  have h := value_coboundary_cup (LinearMap.mul R R) φ ψ s'
    ⟨s'.vertices, s'.mem, s'.card_eq.trans (by omega)⟩ rfl
  rw [show coboundary K R R p φ = 0 from hφ, map_zero] at h
  have h' : value K R R (coboundary K R R (p + q) (cup (LinearMap.mul R R) p q φ ψ)) s' =
      (-1 : ℤ) ^ p • value K R R (cup (LinearMap.mul R R) p (q + 1) φ (coboundary K R R q ψ)) s' :=
    h.trans (zero_add _)
  rw [map_smul]
  refine Eq.trans ?_ (congrArg ((-1 : R) ^ p • ·) h'.symm)
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Property. The square of a cocycle on a cycle depends only on its class. -/
theorem cupForm_eq {p : ℕ} (z : (K.simplicialChainComplex R).X (p + p))
    (hz : ∀ j, ((K.simplicialChainComplex R).d (p + p) j).hom z = 0) (φ φ' : cocycles K R R p)
    (h : φ'.1 - φ.1 ∈ coboundaries K R R p) : cupForm p z φ' = cupForm p z φ := by
  cases p with
  | zero => rw [Subtype.ext (sub_eq_zero.1 h)]
  | succ p =>
    obtain ⟨a, ha⟩ := h
    have hφ : φ'.1 = φ.1 + coboundary K R R p a := by rw [ha, add_sub_cancel]
    change cupPairing (p + 1) (p + 1) z φ'.1 φ'.1 = cupPairing (p + 1) (p + 1) z φ.1 φ.1
    rw [hφ]
    have hδ : coboundary K R R p a ∈ cocycles K R R (p + 1) := coboundary_coboundary R a
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      cupPairing_coboundary_right z (hz _) φ.2 a, cupPairing_coboundary_right z (hz _) hδ a,
      cupPairing_coboundary_left z (hz _) a φ.2, add_zero, add_zero, add_zero]

end General

section Table

variable {M N n : ℕ}

/-- A triangulation given by a table: the rows list the vertices of the `n`-simplices in increasing
order, and every vertex occurs. -/
structure Table (M N n : ℕ) where
  /-- The rows. -/
  row : Fin M → Fin (n + 1) → Fin N
  /-- The rows are increasing. -/
  lt : ∀ i a b, a < b → row i a < row i b
  /-- Every vertex occurs. -/
  exists_eq : ∀ v, ∃ i j, row i j = v

variable (T : Table M N n)

theorem Table.strictMono (i : Fin M) : StrictMono (T.row i) :=
  fun a b h => T.lt i a b h

/-- The complex of a table: the simplices are the nonempty parts of the rows. -/
def Table.complex : AbstractSimplicialComplex (Fin N) where
  faces := {t | t.Nonempty ∧ ∃ i, ∀ v ∈ t, ∃ j, T.row i j = v}
  isRelLowerSet_faces := fun _ h =>
    ⟨h.1, fun _ hts ht => ⟨ht, h.2.imp fun _ hi v hv => hi v (hts hv)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v,
    (T.exists_eq v).imp fun _ hi _ hw => Finset.mem_singleton.1 hw ▸ hi⟩

/-- The simplex of a row. -/
def Table.simplex (i : Fin M) : T.complex.Simplex n where
  vertices := Finset.univ.map ⟨T.row i, (T.strictMono i).injective⟩
  mem := ⟨Finset.univ_nonempty.map, i, fun v hv => by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 hv
    exact ⟨j, hj⟩⟩
  card_eq := by rw [Finset.card_map, Finset.card_fin]

theorem Table.vertex_simplex (i : Fin M) (j : Fin (n + 1)) :
    (T.simplex i).vertex j = T.row i j :=
  Finset.orderEmbOfFin_eq_of_strictMono _ (fun x => Finset.mem_map_of_mem _ (Finset.mem_univ x))
    (T.strictMono i) j

/-- The list of the vertices of a simplex consists of entries of one row, in their order. -/
theorem Table.exists_vertex_eq {k : ℕ} (s : T.complex.Simplex k) :
    ∃ i, ∃ e : Fin (k + 1) → Fin (n + 1),
      (∀ a b, a < b → e a < e b) ∧ (s.vertex : Fin (k + 1) → Fin N) = T.row i ∘ e := by
  obtain ⟨i, hi⟩ := s.mem.2
  choose e he using fun a => hi _ (s.vertex_mem a)
  exact ⟨i, e, fun a b hab => (T.strictMono i).lt_iff_lt.1
    (by rw [he, he]; exact s.vertex.strictMono hab), funext fun a => (he a).symm⟩

/-- The sum of the `n`-simplices with signs. -/
noncomputable def Table.chain (ε : Fin M → ℤ) : (T.complex.simplicialChainComplex ℤ).X n :=
  (∑ i, Finsupp.single (T.simplex i) (ε i) : T.complex.Simplex n →₀ ℤ)

/-- The cochain with the given values on the increasing lists of vertices. -/
noncomputable def Table.cochain {k : ℕ} (a : (Fin (k + 1) → Fin N) → ℤ) :
    (T.complex.simplicialChainComplex ℤ).X k →ₗ[ℤ] ℤ :=
  ofValues T.complex ℤ ℤ fun s => a s.vertex

/-- A cochain is a cocycle when its values on the faces of each simplex have alternating sum
zero. -/
theorem Table.cochain_mem_cocycles {k : ℕ} (a : (Fin (k + 1) → Fin N) → ℤ)
    (h : ∀ e : Fin (k + 2) → Fin (n + 1), (∀ a : Fin (k + 1), e a.castSucc < e a.succ) →
      ∀ i : Fin M,
      ∑ m : Fin (k + 2), (-1) ^ (m : ℕ) * a (fun j => T.row i (e (m.succAbove j))) = 0) :
    T.cochain a ∈ cocycles T.complex ℤ ℤ k := by
  refine ext_value ℤ fun s => ?_
  obtain ⟨i, e, he, hs⟩ := T.exists_vertex_eq s
  rw [value_coboundary]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h e (fun a => he _ _ a.castSucc_lt_succ) i)
  rw [Table.cochain, value_ofValues, smul_eq_mul]
  refine congrArg (fun w => (-1) ^ (m : ℕ) * a w) (funext fun j => ?_)
  exact (Finset.orderEmbOfFin_erase s.vertices s.card_eq m _ j).trans (congrFun hs _)

/-- The signed sum is a cycle when the faces cancel in pairs: `σ i m` is the other face that is
equal to the face number `m` of the row `i`. -/
theorem Table.d_chain {k : ℕ} (T : Table M N (k + 1)) (ε : Fin M → ℤ)
    (σ : Fin M → Fin (k + 2) → Fin M × Fin (k + 2))
    (h : ∀ i m, σ (σ i m).1 (σ i m).2 = (i, m) ∧
      (∀ j, T.row (σ i m).1 ((σ i m).2.succAbove j) = T.row i (m.succAbove j)) ∧
      ε i * (-1) ^ (m : ℕ) + ε (σ i m).1 * (-1) ^ ((σ i m).2 : ℕ) = 0) :
    ((T.complex.simplicialChainComplex ℤ).d (k + 1) k).hom (T.chain ε) = 0 := by
  refine (LinearMap.congr_fun (AbstractSimplicialComplex.simplicialChainComplexTests.d_hom
    T.complex ℤ k) _).trans ?_
  have hv : ∀ i (m : Fin (k + 2)) j,
      ((T.simplex i).deleteVertex m).vertex j = T.row i (m.succAbove j) := fun i m j =>
    (Finset.orderEmbOfFin_erase _ _ m _ j).trans (T.vertex_simplex i _)
  have hsum : AbstractSimplicialComplex.simplicialBoundaryMap T.complex ℤ k
      (∑ i, Finsupp.single (T.simplex i) (ε i)) = ∑ x : Fin M × Fin (k + 2),
        Finsupp.single ((T.simplex x.1).deleteVertex x.2) (ε x.1 * (-1) ^ (x.2 : ℕ)) := by
    simp only [map_sum, AbstractSimplicialComplex.simplicialBoundaryMap,
      Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, mul_one,
      Fintype.sum_prod_type]
  have hadd : ∀ i m, Finsupp.single ((T.simplex i).deleteVertex m) (ε i * (-1) ^ (m : ℕ)) +
      Finsupp.single ((T.simplex (σ i m).1).deleteVertex (σ i m).2)
        (ε (σ i m).1 * (-1) ^ ((σ i m).2 : ℕ)) = 0 := fun i m => by
    rw [simplex_ext fun j => (hv _ (σ i m).2 j).trans (((h i m).2.1 j).trans (hv i m j).symm),
      ← Finsupp.single_add, (h i m).2.2, Finsupp.single_zero]
  refine hsum.trans (Finset.sum_involution (fun x _ => σ x.1 x.2) (fun x _ => hadd x.1 x.2)
    (fun x _ hx hσ => hx ?_) (fun _ _ => Finset.mem_univ _) fun x _ => (h x.1 x.2).1)
  have h0 := (h x.1 x.2).2.2
  rw [hσ] at h0
  rw [show ε x.1 * (-1) ^ (x.2 : ℕ) = 0 by omega, Finsupp.single_zero]

/-- The pairing on the signed sum, in terms of the table. -/
theorem Table.cupPairing_chain {p q : ℕ} (T : Table M N (p + q)) (ε : Fin M → ℤ)
    (a : (Fin (p + 1) → Fin N) → ℤ) (b : (Fin (q + 1) → Fin N) → ℤ) :
    cupPairing p q (T.chain ε) (T.cochain a) (T.cochain b) =
      ∑ i, ε i * (a (fun j => T.row i (Fin.castLE (by omega) j)) *
        b fun j => T.row i (Fin.natAdd p j)) := by
  refine (map_sum (cup (LinearMap.mul ℤ ℤ) p q (T.cochain a) (T.cochain b)) _ _).trans
    (Finset.sum_congr rfl fun i _ => (cupPairing_single _ _ _ _).trans ?_)
  rw [Table.cochain, Table.cochain, value_ofValues, value_ofValues]
  refine congrArg₂ (fun x y => ε i * (a x * b y)) (funext fun j => ?_) (funext fun j => ?_)
  · exact (vertex_face _ _ j).trans (T.vertex_simplex i _)
  · exact (vertex_face (k := q) (n := p + q) _ _ j).trans (T.vertex_simplex i _)

end Table

section Torus

/-- The torus with seven vertices: the triangles `{i, i + 1, i + 3}` and `{i, i + 2, i + 3}` of
residues modulo `7`. -/
def torus : Table 14 7 2 where
  row := ![![0, 1, 3], ![0, 1, 5], ![0, 2, 3], ![0, 2, 6], ![0, 4, 5], ![0, 4, 6], ![1, 2, 4],
    ![1, 2, 6], ![1, 3, 4], ![1, 5, 6], ![2, 3, 5], ![2, 4, 5], ![3, 4, 6], ![3, 5, 6]]
  lt := by decide +kernel
  exists_eq := by decide +kernel

/-- The signs of the triangles for an orientation of the torus. -/
def torusSign : Fin 14 → ℤ :=
  ![1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1]

/-- How often an edge of the torus, seen as a step of length at most `3` around the circle of
residues modulo `7`, passes from `6` to `0`; it counts as `-1` when it passes from `0` to `6`. -/
def wrap (w : Fin 2 → Fin 7) : ℤ :=
  if (w 0 : ℕ) + 4 ≤ w 1 then -1 else 0

/-- The second coordinate of an edge of the torus, in the plane where the steps `1`, `2` and `3` are
`(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def height (w : Fin 2 → Fin 7) : ℤ :=
  ![0, 0, 1, 1, -1, -1, 0] (w 1 - w 0)

theorem wrap_mem : torus.cochain wrap ∈ cocycles torus.complex ℤ ℤ 1 :=
  torus.cochain_mem_cocycles wrap (by decide +kernel)

theorem height_mem : torus.cochain height ∈ cocycles torus.complex ℤ ℤ 1 :=
  torus.cochain_mem_cocycles height (by decide +kernel)

/-- The other triangle at each edge of a triangle of the torus, and the place of the edge in it. -/
def torusGlue : Fin 14 → Fin 3 → Fin 14 × Fin 3 :=
  ![![(8, 2), (2, 1), (1, 2)], ![(9, 2), (4, 1), (0, 2)], ![(10, 2), (0, 1), (3, 2)],
    ![(7, 0), (5, 1), (2, 2)], ![(11, 0), (1, 1), (5, 2)], ![(12, 0), (3, 1), (4, 2)],
    ![(11, 2), (8, 1), (7, 2)], ![(3, 0), (9, 1), (6, 2)], ![(12, 2), (6, 1), (0, 0)],
    ![(13, 0), (7, 1), (1, 0)], ![(13, 2), (11, 1), (2, 0)], ![(4, 0), (10, 1), (6, 0)],
    ![(5, 0), (13, 1), (8, 0)], ![(9, 0), (12, 1), (10, 0)]]

/-- Example. The signed sum of the triangles of the torus is a cycle. -/
theorem d_torus :
    ((torus.complex.simplicialChainComplex ℤ).d 2 1).hom (torus.chain torusSign) = 0 :=
  torus.d_chain (k := 1) torusSign torusGlue (by decide +kernel)

/-- Example (the torus). The products of the two cocycles on the fundamental cycle are `1` and `-1`
in the two orders, and their squares are `0`. -/
theorem cupPairing_torus :
    cupPairing 1 1 (torus.chain torusSign) (torus.cochain wrap) (torus.cochain height) = 1 ∧
    cupPairing 1 1 (torus.chain torusSign) (torus.cochain height) (torus.cochain wrap) = -1 ∧
    cupForm 1 (torus.chain torusSign) ⟨torus.cochain wrap, wrap_mem⟩ = 0 ∧
    cupForm 1 (torus.chain torusSign) ⟨torus.cochain height, height_mem⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals exact (Table.cupPairing_chain (p := 1) (q := 1) torus _ _ _).trans (by decide +kernel)

end Torus

section ProjectivePlane

/-- The complex projective plane with nine vertices. -/
def plane : Table 36 9 4 where
  row := ![![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 2, 4, 5], ![0, 1, 3, 4, 6], ![0, 1, 3, 5, 7],
    ![0, 1, 3, 6, 7], ![0, 1, 4, 5, 6], ![0, 1, 5, 6, 8], ![0, 1, 5, 7, 8], ![0, 1, 6, 7, 8],
    ![0, 2, 3, 4, 8], ![0, 2, 3, 5, 8], ![0, 2, 4, 5, 6], ![0, 2, 4, 6, 7], ![0, 2, 4, 7, 8],
    ![0, 2, 5, 6, 8], ![0, 2, 6, 7, 8], ![0, 3, 4, 6, 7], ![0, 3, 4, 7, 8], ![0, 3, 5, 7, 8],
    ![1, 2, 3, 4, 8], ![1, 2, 3, 5, 7], ![1, 2, 3, 6, 7], ![1, 2, 3, 6, 8], ![1, 2, 4, 5, 7],
    ![1, 2, 4, 7, 8], ![1, 2, 6, 7, 8], ![1, 3, 4, 6, 8], ![1, 4, 5, 6, 8], ![1, 4, 5, 7, 8],
    ![2, 3, 5, 6, 7], ![2, 3, 5, 6, 8], ![2, 4, 5, 6, 7], ![3, 4, 5, 6, 7], ![3, 4, 5, 6, 8],
    ![3, 4, 5, 7, 8]]
  lt := by decide +kernel
  exists_eq := by decide +kernel

/-- The signs of the simplices for the orientation of the complex projective plane. -/
def planeSign : Fin 36 → ℤ :=
  ![-1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1,
    -1, -1, 1, -1, 1, 1, -1, 1, -1]

/-- A cocycle of the complex projective plane, with the value `1` on eight triangles and `-1` on
eight others. -/
def planeClass (w : Fin 3 → Fin 9) : ℤ :=
  if (w 0, w 1, w 2) ∈ [(0, 3, 6), (0, 4, 5), (0, 4, 6), (2, 4, 5), (2, 4, 6), (3, 6, 7), (4, 6, 7),
      (5, 6, 7)] then 1
  else if (w 0, w 1, w 2) ∈ [(0, 1, 2), (0, 1, 3), (0, 1, 4), (1, 2, 5), (1, 3, 5), (1, 3, 7),
      (2, 3, 7), (2, 5, 7)] then -1
  else 0

theorem planeClass_mem : plane.cochain planeClass ∈ cocycles plane.complex ℤ ℤ 2 :=
  plane.cochain_mem_cocycles planeClass (by decide +kernel)

/-- The other 4-simplex at each face of a 4-simplex of the complex projective plane, and the place
of the face in it. -/
def planeGlue : Fin 36 → Fin 5 → Fin 36 × Fin 5 :=
  ![![(20, 4), (10, 4), (3, 4), (2, 4), (1, 4)], ![(21, 4), (11, 4), (4, 4), (2, 3), (0, 4)],
    ![(24, 4), (12, 4), (6, 4), (1, 3), (0, 3)], ![(27, 4), (17, 4), (6, 3), (5, 4), (0, 2)],
    ![(21, 1), (19, 4), (8, 4), (5, 3), (1, 2)], ![(22, 1), (17, 2), (9, 4), (4, 3), (3, 3)],
    ![(28, 4), (12, 1), (7, 4), (3, 2), (2, 2)], ![(28, 1), (15, 1), (9, 3), (8, 3), (6, 2)],
    ![(29, 1), (19, 1), (9, 2), (7, 3), (4, 2)], ![(26, 1), (16, 1), (8, 2), (7, 2), (5, 2)],
    ![(20, 0), (18, 3), (14, 3), (11, 3), (0, 1)], ![(31, 3), (19, 3), (15, 3), (10, 3), (1, 1)],
    ![(32, 4), (6, 1), (15, 4), (13, 4), (2, 1)], ![(32, 2), (17, 1), (16, 4), (14, 4), (12, 3)],
    ![(25, 0), (18, 1), (16, 2), (10, 2), (13, 3)], ![(31, 1), (7, 1), (16, 3), (11, 2), (12, 2)],
    ![(26, 0), (9, 1), (14, 2), (15, 2), (13, 2)], ![(33, 2), (13, 1), (5, 1), (18, 4), (3, 1)],
    ![(35, 2), (14, 1), (19, 2), (10, 1), (17, 3)], ![(35, 1), (8, 1), (18, 2), (11, 1), (4, 1)],
    ![(10, 0), (27, 3), (25, 3), (23, 3), (0, 0)], ![(30, 3), (4, 0), (24, 2), (22, 3), (1, 0)],
    ![(30, 2), (5, 0), (26, 4), (21, 3), (23, 4)], ![(31, 2), (27, 2), (26, 3), (20, 3), (22, 4)],
    ![(32, 3), (29, 4), (21, 2), (25, 4), (2, 0)], ![(14, 0), (29, 2), (26, 2), (20, 2), (24, 3)],
    ![(16, 0), (9, 0), (25, 2), (23, 2), (22, 2)], ![(34, 2), (28, 2), (23, 1), (20, 1), (3, 0)],
    ![(34, 0), (7, 0), (27, 1), (29, 3), (6, 0)], ![(35, 0), (8, 0), (25, 1), (28, 3), (24, 1)],
    ![(33, 1), (32, 1), (22, 0), (21, 0), (31, 4)], ![(34, 1), (15, 0), (23, 0), (11, 0), (30, 4)],
    ![(33, 0), (30, 1), (13, 0), (24, 0), (12, 0)], ![(32, 0), (30, 0), (17, 0), (35, 4), (34, 4)],
    ![(28, 0), (31, 0), (27, 0), (35, 3), (33, 4)], ![(29, 0), (19, 0), (18, 0), (34, 3), (33, 3)]]

/-- Example. The signed sum of the simplices of the complex projective plane is a cycle. -/
theorem d_plane :
    ((plane.complex.simplicialChainComplex ℤ).d 4 3).hom (plane.chain planeSign) = 0 :=
  plane.d_chain (k := 3) planeSign planeGlue (by decide +kernel)

/-- Example (the complex projective plane). The cocycle has the square `1`. -/
theorem cupForm_plane :
    cupForm 2 (plane.chain planeSign) ⟨plane.cochain planeClass, planeClass_mem⟩ = 1 :=
  (Table.cupPairing_chain (p := 2) (q := 2) plane _ _ _).trans (by decide +kernel)

end ProjectivePlane

end Published2.SimplicialCup.Sanity
