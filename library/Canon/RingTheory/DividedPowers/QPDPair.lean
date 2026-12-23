import Canon.RingTheory.Prism.Basic

open CategoryTheory

universe u

section QInteger

variable {R : Type*} [CommRing R]

/-- The q-integer `[n]_q = (q^n - 1)/(q - 1) = 1 + q + ⋯ + q^{n-1}` of a natural number `n`, for
an element `q` of a commutative ring; `[0]_q = 0`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, p. 88, prose.
Catalogue: nt-not-q-integer-and-q-factorial. -/
def qNat (q : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, q ^ i

/-- The q-factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q`; `[0]_q! = 1`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, p. 88, prose.
Catalogue: nt-not-q-integer-and-q-factorial. -/
def qNatFactorial (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, qNat q (i + 1)

end QInteger

namespace DeltaStructure

variable {p : ℕ} {R : Type*} [CommRing R]

/-- The divided `[p]_q`-th power `γ(x) = φ(x)/[p]_q - δ(x)` of an element `x` of a
`[p]_q`-torsionfree δ-ring with `φ(x) ∈ [p]_q R`. Torsionfreeness makes the quotient `φ(x)/[p]_q`
unique. When `q = 1`, `p γ(x) = x^p`, so `γ(x) = (p - 1)! · x^p/p!`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Notation 16.1, final paragraph.
Catalogue: nt-con-the-divided-p-q-th-power-x. -/
noncomputable def qDividedPow (D : DeltaStructure p R) (q : R) (_hq : IsSMulRegular R (qNat q p))
    (x : R) (hx : D.frobenius x ∈ Ideal.span {qNat q p}) : R :=
  (Ideal.mem_span_singleton'.1 hx).choose - D.delta x

end DeltaStructure

/-- A q-PD pair `(D, I)`: a δ-pair over `(A, (q - 1))`, `A = ℤ_p⟦q - 1⟧`, given by the image
`q ∈ D` (of rank one) with `q - 1 ∈ I`, such that (1) `φ(I) ⊆ [p]_q D` and `γ(I) ⊆ I`; (2)
`(D, ([p]_q))` is a bounded prism (so `D` is derived `(p, [p]_q)`-complete) and `D` is
`[p]_q`-torsionfree; (3) `D/(q - 1)` is `p`-torsionfree, of finite `(p, [p]_q)`-complete Tor
amplitude over `D`. `D → D/I` is the q-PD thickening and `I` the q-PD ideal.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
structure QPDPair (p : ℕ) extends DeltaPair.{u} p where
  /-- The image in `D` of the variable `q` of `A = ℤ_p⟦q - 1⟧`. -/
  q : carrier
  delta_q : delta.delta q = 0
  sub_one_mem : q - 1 ∈ ideal
  isPrism : DeltaPair.IsPrism { carrier := carrier, delta := delta, ideal := Ideal.span {qNat q p} }
  isBounded : Prism.IsBounded
    { carrier := carrier, delta := delta, ideal := Ideal.span {qNat q p}, isPrism := isPrism }
  isSMulRegular : IsSMulRegular carrier (qNat q p)
  frobenius_mem : ∀ x ∈ ideal, delta.frobenius x ∈ Ideal.span {qNat q p}
  qDividedPow_mem : ∀ x (hx : delta.frobenius x ∈ Ideal.span {qNat q p}), x ∈ ideal →
    delta.qDividedPow q isSMulRegular x hx ∈ ideal
  torsionFree : ∀ y : carrier ⧸ Ideal.span {q - 1},
    (p : carrier ⧸ Ideal.span {q - 1}) * y = 0 → y = 0
  torAmplitude : ∃ n : ℕ, ∀ N : ModuleCat.{u} carrier,
    (∀ a ∈ Ideal.span {(p : carrier), qNat q p}, ∀ y : N, a • y = 0) → ∀ k : ℕ,
      Limits.IsZero (((Tor' (ModuleCat.{u} carrier) (n + k + 1)).obj
        (ModuleCat.of carrier (carrier ⧸ Ideal.span {q - 1}))).obj N)

namespace QPDPair

variable {p : ℕ}

/-- A map of q-PD pairs: a map of δ-pairs `(D, I) → (D', I')` that is a map of δ-`A`-algebras,
i.e. sends `q` to `q`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
structure Hom (P Q : QPDPair.{u} p) extends toDeltaPairHom : P.toDeltaPair.Hom Q.toDeltaPair where
  map_q : toRingHom P.q = Q.q

/-- The category of q-PD pairs, with maps `QPDPair.Hom`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2.
Catalogue: nt-def-q-pd-pair-q-divided-power-algebra. -/
instance : Category (QPDPair.{u} p) where
  Hom := Hom
  id P := { toDeltaPairHom := DeltaPair.Hom.id P.toDeltaPair, map_q := rfl }
  comp f g :=
    { toDeltaPairHom := g.toDeltaPairHom.comp f.toDeltaPairHom
      map_q := (congrArg g.toRingHom f.map_q).trans g.map_q }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A q-PD pair `(D, I)` is a δ-PD pair if `q - 1 = 0` in `D`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2, final sentence.
Catalogue: nt-def-pd-pair. -/
def IsDeltaPD (P : QPDPair.{u} p) : Prop :=
  P.q - 1 = 0

/-- `(E, ι, z)` is `E = P{φ(x_1)/[p]_q, …, φ(x_r)/[p]_q}^∧`, obtained from a δ-`D`-algebra `P`
(structure map `f`) by freely adjoining `z_i = φ(x_i)/[p]_q` in derived `(p, [p]_q)`-complete
δ-rings: `E` is derived `(p, [p]_q)`-complete, `[p]_q z_i = ι(φ(x_i))`, and for every such `T`,
δ-map `g : P → T` and `t_i` with `[p]_q t_i = g(φ(x_i))` there is a unique δ-map `h : E → T` with
`h ∘ ι = g` and `h(z_i) = t_i`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Lemma 16.10(1).
Catalogue: nt-con-freely-adjoining-divided-p-q-th-powers-of-a-regular-sequence. -/
def IsAdjoinQDividedPow (D : QPDPair.{u} p) {P E : Type u} [CommRing P] [CommRing E]
    {DP : DeltaStructure p P} {DE : DeltaStructure p E} (f : D.delta.Hom DP) {r : ℕ}
    (x : Fin r → P) (ι : DP.Hom DE) (z : Fin r → E) : Prop :=
  (∀ a ∈ Ideal.span {(p : E), qNat (ι.toRingHom (f.toRingHom D.q)) p},
      Function.Bijective fun y : ℕ → E => fun n => y n - a * y (n + 1)) ∧
    (∀ i, qNat (ι.toRingHom (f.toRingHom D.q)) p * z i = ι.toRingHom (DP.frobenius (x i))) ∧
    ∀ (T : Type u) [CommRing T] (DT : DeltaStructure p T) (g : DP.Hom DT),
      (∀ a ∈ Ideal.span {(p : T), qNat (g.toRingHom (f.toRingHom D.q)) p},
        Function.Bijective fun y : ℕ → T => fun n => y n - a * y (n + 1)) →
      ∀ t : Fin r → T,
        (∀ i, qNat (g.toRingHom (f.toRingHom D.q)) p * t i = g.toRingHom (DP.frobenius (x i))) →
        ∃! h : DE.Hom DT, h.toRingHom.comp ι.toRingHom = g.toRingHom ∧ ∀ i, h.toRingHom (z i) = t i

end QPDPair

variable (p : ℕ) in
/-- The category of δ-PD pairs: the full subcategory of q-PD pairs with `q - 1 = 0`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 16.2, final sentence.
Catalogue: nt-def-pd-pair. -/
abbrev DeltaPDPair : Type (u + 1) :=
  ObjectProperty.FullSubcategory (QPDPair.IsDeltaPD (p := p))
