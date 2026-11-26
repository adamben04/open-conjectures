/-!
# Standalone Pure Lean 4 Verification of 5- and 6-Vertex Counterexamples
# for Problems 11.1 (Looped Case) and 11.2 (Graphs with Loops) of arXiv:2609.07728v2

Paper:
  Anatol Kirillov, Gleb Nenashev, Boris Shapiro, Arkady Vaintrob,
  "The Loopy Polynomial: from Tutte's Universal V-Function to Bizonotopal Geometry",
  arXiv:2609.07728v2 (18 Oct 2026).

Scope note:
  * Problems 11.1 and 11.2 for *loopless* multigraphs remain OPEN.
  * When loops are allowed, the ordinary loopy polynomial L_G does NOT determine:
      - the refined loopy polynomial Lhat_G (Definition 6.1) / extended U-polynomial U_G^ext (Eq. 6.4),
      - the generalized degree polynomial GD_G (Eq. 6.8),
      - the ordinary U-polynomial U_G (Eq. 5.10),
      - Tutte's universal V-function V_G (Eq. 5.1 / 5.4), or
      - the bivariate Ising polynomial Z(G, x, y) (Eq. 6.10).
  * Prior art note: an 8-vertex tree pair with 1 loop refuting the looped version of
    Problem 11.2 (v1 Problem 11.3) was posted on GitHub by `the-omega-institute/trureturing`
    (PR #8604, Sept 18, 2026). The three witnesses formalized here reduce the vertex count
    to n = 5 (Witnesses 1 and 2) and n = 6 with simple non-loop edges and a single loop
    (Witness 3), additionally separate Tutte's universal V-function V_G (unlike the 8-vertex
    tree pair), and demonstrate via Witness 2 (P_5 with loops) that even knowing BOTH L_G and
    U_G (and the underlying tree P_5) does not determine Lhat_G, V_G, or GD_G.

Verification guarantees:
  * Pure Lean 4.36.0 (`Init` / `Std` only — zero Mathlib dependency).
  * Zero `sorry`, zero `native_decide`, standard axioms only (checked via `#print axioms`).
-/

namespace LoopyCounterexamples

/-! ## 1. Basic List & Arithmetic Utilities -/

def getNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNat xs k

def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, d => (x + d) :: xs
  | x :: xs, k + 1, d => x :: addAt xs k d

def rangeNat (n : Nat) : List Nat :=
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | k + 1 => go k (k :: acc)
  go n []

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

def lePairNat (a b : Nat × Nat) : Bool :=
  Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.ble a.2 b.2)

def insertPairNat (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if lePairNat x y then x :: y :: ys else y :: insertPairNat x ys

def sortPairNat : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertPairNat x (sortPairNat xs)

def ltListNat : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if Nat.beq x y then ltListNat xs ys else Nat.blt x y

def ltPairNat (a b : Nat × Nat) : Bool :=
  if Nat.beq a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1

def ltListPairNat : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if Nat.beq x.1 y.1 && Nat.beq x.2 y.2 then ltListPairNat xs ys else ltPairNat x y

def ltLoopyMon (a b : Nat × List Nat) : Bool :=
  if Nat.beq a.1 b.1 then ltListNat a.2 b.2 else Nat.blt a.1 b.1

def ltGDMon (a b : Nat × Nat × Nat) : Bool :=
  if Nat.beq a.1 b.1 then
    if Nat.beq a.2.1 b.2.1 then Nat.blt a.2.2 b.2.2 else Nat.blt a.2.1 b.2.1
  else Nat.blt a.1 b.1

def ltIsingMon (a b : Int × Int) : Bool :=
  if a.1 == b.1 then decide (a.2 < b.2) else decide (a.1 < b.1)

def indexList {α : Type} (xs : List α) : List (Nat × α) :=
  let rec go (i : Nat) : List α → List (Nat × α)
    | [] => []
    | a :: as => (i, a) :: go (i + 1) as
  go 0 xs

def uniqueNats : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let u := uniqueNats xs
    if u.contains x then u else x :: u

def countEq (xs : List Nat) (target : Nat) : Nat :=
  xs.foldl (fun acc x => if Nat.beq x target then acc + 1 else acc) 0

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def negOnePow (k : Nat) : Int :=
  if k % 2 == 0 then 1 else -1

/-! ## 2. Exact Multivariate Polynomials over `Int` with Certified Normalization -/

/-- A formal linear combination of monomials `M` with integer coefficients. -/
abbrev FormalPoly (M : Type) := List (M × Int)

/-- Mathematical coefficient of monomial `m` in formal polynomial `p`. -/
def coeff {M : Type} [DecidableEq M] : FormalPoly M → M → Int
  | [], _ => 0
  | (k, c) :: rest, m => (if k = m then c else 0) + coeff rest m

/-- Exact polynomial equality: equal coefficient at every monomial. -/
def PolyEq {M : Type} [DecidableEq M] (p q : FormalPoly M) : Prop :=
  ∀ m : M, coeff p m = coeff q m

theorem coeff_append {M : Type} [DecidableEq M] (p q : FormalPoly M) (m : M) :
    coeff (p ++ q) m = coeff p m + coeff q m := by
  induction p with
  | nil => simp [coeff]
  | cons kv rest ih =>
    rcases kv with ⟨k, c⟩
    simp [coeff, ih, Int.add_assoc]

def insertTerm {M : Type} [DecidableEq M] (lt : M → M → Bool) (k : M) (c : Int) :
    FormalPoly M → FormalPoly M
  | [] => if c == 0 then [] else [(k, c)]
  | (k', c') :: rest =>
    if k == k' then
      let s := c + c'
      if s == 0 then rest else (k', s) :: rest
    else if lt k k' then
      if c == 0 then (k', c') :: rest else (k, c) :: (k', c') :: rest
    else
      (k', c') :: insertTerm lt k c rest

def addNorm {M : Type} [DecidableEq M] (lt : M → M → Bool) :
    FormalPoly M → FormalPoly M → FormalPoly M
  | [], q => q
  | (k, c) :: rest, q => insertTerm lt k c (addNorm lt rest q)

def normalize {M : Type} [DecidableEq M] (lt : M → M → Bool) :
    FormalPoly M → FormalPoly M
  | [] => []
  | (k, c) :: rest => insertTerm lt k c (normalize lt rest)

theorem coeff_insertTerm {M : Type} [DecidableEq M] (lt : M → M → Bool)
    (k : M) (c : Int) (p : FormalPoly M) (m : M) :
    coeff (insertTerm lt k c p) m = (if k = m then c else 0) + coeff p m := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [coeff]
    · have hbc : (c == 0) = false := beq_false_of_ne hc
      simp [hbc, coeff]
  | cons kv rest ih =>
    rcases kv with ⟨k', c'⟩
    unfold insertTerm
    by_cases hkk' : k = k'
    · subst hkk'
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c + c' = 0
      · have hbs : (c + c' == 0) = true := beq_iff_eq.mpr hs
        simp only [hbs, ↓reduceIte, coeff]
        by_cases hkm : k = m
        · simp [hkm, ← Int.add_assoc, hs]
        · simp [hkm]
      · have hbs : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [hbs, Bool.false_eq_true, ↓reduceIte, coeff]
        by_cases hkm : k = m
        · simp [hkm, Int.add_assoc]
        · simp [hkm]
    · have hbkk : (k == k') = false := beq_false_of_ne hkk'
      simp only [hbkk, Bool.false_eq_true, ↓reduceIte]
      cases hlt : lt k k'
      · simp only [Bool.false_eq_true, ↓reduceIte, coeff, ih]
        omega
      · simp only [↓reduceIte]
        by_cases hc : c = 0
        · subst hc; simp [coeff]
        · have hbc : (c == 0) = false := beq_false_of_ne hc
          simp [hbc, coeff]

theorem coeff_addNorm {M : Type} [DecidableEq M] (lt : M → M → Bool)
    (p q : FormalPoly M) (m : M) :
    coeff (addNorm lt p q) m = coeff p m + coeff q m := by
  induction p with
  | nil => simp [addNorm, coeff]
  | cons kv rest ih =>
    rcases kv with ⟨k, c⟩
    simp only [addNorm, coeff, coeff_insertTerm, ih, Int.add_assoc]

/-- Unconditional soundness of normalization for ANY comparator `lt`. -/
theorem coeff_normalize {M : Type} [DecidableEq M] (lt : M → M → Bool)
    (p : FormalPoly M) (m : M) :
    coeff (normalize lt p) m = coeff p m := by
  induction p with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, c⟩
    simp only [normalize, coeff, coeff_insertTerm, ih]

/-- Certified equality check: matching normalized forms implies exact polynomial equality. -/
theorem polyEq_of_normalize_eq {M : Type} [DecidableEq M] (lt : M → M → Bool)
    (p q : FormalPoly M) (h : normalize lt p = normalize lt q) : PolyEq p q := by
  intro m
  rw [← coeff_normalize lt p m, ← coeff_normalize lt q m, h]

/-- Direct equality of formal polynomials implies `PolyEq`. -/
theorem polyEq_of_eq {M : Type} [DecidableEq M] {p q : FormalPoly M}
    (h : p = q) : PolyEq p q :=
  fun _ => congrArg (fun r => coeff r _) h

/-- Certified inequality check: a single disagreeing monomial refutes polynomial equality. -/
theorem not_polyEq_of_coeff_ne {M : Type} [DecidableEq M] {p q : FormalPoly M}
    (m : M) (h : coeff p m ≠ coeff q m) : ¬ PolyEq p q :=
  fun heq => h (heq m)

/-! ### Balanced-Tree Subset and Split Summations (Depth `|E|`, Sound by 3-Line Induction) -/

/-- Balanced binary-tree sum of polynomials over all `2^|xs|` subsets of `xs`. -/
def treeSubsetsPoly {α M : Type} [DecidableEq M] (lt : M → M → Bool)
    (term : List α → FormalPoly M) : List α → List α → FormalPoly M
  | [], chosen => term chosen
  | x :: xs, chosen =>
    addNorm lt (treeSubsetsPoly lt term xs chosen) (treeSubsetsPoly lt term xs (x :: chosen))

/-- Balanced binary-tree sum of integer values over all `2^|xs|` subsets of `xs`. -/
def treeSubsetsInt {α : Type} (val : List α → Int) : List α → List α → Int
  | [], chosen => val chosen
  | x :: xs, chosen => treeSubsetsInt val xs chosen + treeSubsetsInt val xs (x :: chosen)

theorem coeff_treeSubsetsPoly {α M : Type} [DecidableEq M] (lt : M → M → Bool)
    (term : List α → FormalPoly M) (xs chosen : List α) (m : M) :
    coeff (treeSubsetsPoly lt term xs chosen) m =
    treeSubsetsInt (fun S => coeff (term S) m) xs chosen := by
  induction xs generalizing chosen with
  | nil => rfl
  | cons x rest ih =>
    simp only [treeSubsetsPoly, treeSubsetsInt, coeff_addNorm, ih]

/-- Balanced binary-tree sum of polynomials over all `2^|xs|` `(included, omitted)` splits of `xs`. -/
def treeSplitsPoly {α M : Type} [DecidableEq M] (lt : M → M → Bool)
    (term : List α → List α → FormalPoly M) : List α → List α → List α → FormalPoly M
  | [], inc, exc => term inc exc
  | x :: xs, inc, exc =>
    addNorm lt (treeSplitsPoly lt term xs inc (x :: exc))
               (treeSplitsPoly lt term xs (x :: inc) exc)

/-- Balanced binary-tree sum of integer values over all `2^|xs|` `(included, omitted)` splits of `xs`. -/
def treeSplitsInt {α : Type} (val : List α → List α → Int) : List α → List α → List α → Int
  | [], inc, exc => val inc exc
  | x :: xs, inc, exc =>
    treeSplitsInt val xs inc (x :: exc) + treeSplitsInt val xs (x :: inc) exc

theorem coeff_treeSplitsPoly {α M : Type} [DecidableEq M] (lt : M → M → Bool)
    (term : List α → List α → FormalPoly M) (xs inc exc : List α) (m : M) :
    coeff (treeSplitsPoly lt term xs inc exc) m =
    treeSplitsInt (fun i e => coeff (term i e) m) xs inc exc := by
  induction xs generalizing inc exc with
  | nil => rfl
  | cons x rest ih =>
    simp only [treeSplitsPoly, treeSplitsInt, coeff_addNorm, ih]

/-! ## 3. Multigraphs with Loops and Graph Isomorphism -/

/-- A finite undirected multigraph on vertex set `{0, ..., n - 1}` with non-loop edges
    listed with multiplicity in `edges` and vertex loop counts in `loops`. -/
structure LoopyGraph where
  n : Nat
  edges : List (Nat × Nat)
  loops : List Nat
  deriving Repr, DecidableEq

/-- Well-formedness: `loops` has one entry per vertex, and every listed edge in `edges`
    connects two distinct vertices in `{0, ..., n - 1}`. -/
def LoopyGraph.Valid (G : LoopyGraph) : Prop :=
  G.loops.length = G.n ∧ ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n ∧ e.1 ≠ e.2

def LoopyGraph.loopAt (G : LoopyGraph) (v : Nat) : Nat :=
  getNat G.loops v

/-- Multiplicity of non-loop edges between `u` and `v` (undirected). -/
def LoopyGraph.edgeMult (G : LoopyGraph) (u v : Nat) : Nat :=
  G.edges.foldl (fun acc e =>
    if (Nat.beq e.1 u && Nat.beq e.2 v) || (Nat.beq e.1 v && Nat.beq e.2 u)
    then acc + 1 else acc) 0

/-- Non-loop degree `δ_G(v)` of vertex `v` (number of incident non-loop edges). -/
def LoopyGraph.delta (G : LoopyGraph) (v : Nat) : Nat :=
  (rangeNat G.n).foldl (fun acc w => acc + G.edgeMult v w) 0

/-- All edges of `G` including loops (each loop at `v` written as `(v, v)`). -/
def LoopyGraph.allEdges (G : LoopyGraph) : List (Nat × Nat) :=
  let rec loopEdges (v : Nat) : List Nat → List (Nat × Nat)
    | [] => []
    | k :: ks => List.replicate k (v, v) ++ loopEdges (v + 1) ks
  G.edges ++ loopEdges 0 G.loops

/-- Total number of edges `m(G)` (non-loop edges plus loops, with multiplicity). -/
def LoopyGraph.totalEdges (G : LoopyGraph) : Nat :=
  G.edges.length + G.loops.foldl (· + ·) 0

/-- Graph obtained by reversing the order of non-loop edges (for order-independence checks). -/
def LoopyGraph.revEdges (G : LoopyGraph) : LoopyGraph :=
  { G with edges := G.edges.reverse }

/-- Exact isomorphism of multigraphs with loops: a bijection between vertex sets
    preserving loop multiplicities at every vertex and non-loop edge multiplicities
    between every pair of vertices. -/
def IsIsomorphic (G₁ G₂ : LoopyGraph) : Prop :=
  ∃ (f : Fin G₁.n → Fin G₂.n) (g : Fin G₂.n → Fin G₁.n),
    (∀ x, g (f x) = x) ∧
    (∀ y, f (g y) = y) ∧
    (∀ v : Fin G₁.n, G₁.loopAt v.val = G₂.loopAt (f v).val) ∧
    (∀ u v : Fin G₁.n, G₁.edgeMult u.val v.val = G₂.edgeMult (f u).val (f v).val)

/-! ### Helper lemma: isomorphism preserves non-loop degree `δ_G(v)` -/

theorem foldl_sum_fin_bijection {n₁ n₂ : Nat}
    (f : Fin n₁ → Fin n₂) (g : Fin n₂ → Fin n₁)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (h₁ : Nat → Nat) (h₂ : Nat → Nat)
    (heq : ∀ w : Fin n₁, h₁ w.val = h₂ (f w).val) :
    (rangeNat n₁).foldl (fun acc w => acc + h₁ w) 0 =
    (rangeNat n₂).foldl (fun acc w => acc + h₂ w) 0 := by
  have hgo : ∀ (m : Nat) (acc : List Nat), rangeNat.go m acc = rangeNat m ++ acc := by
    intro m
    induction m with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      calc rangeNat.go (k + 1) acc
          = rangeNat.go k (k :: acc) := rfl
        _ = rangeNat k ++ (k :: acc) := ih (k :: acc)
        _ = (rangeNat k ++ [k]) ++ acc := by simp [List.append_assoc]
        _ = rangeNat.go k [k] ++ acc := by rw [← ih [k]]
        _ = rangeNat (k + 1) ++ acc := rfl
  have hrange_succ : ∀ k, rangeNat (k + 1) = rangeNat k ++ [k] := by
    intro k
    calc rangeNat (k + 1) = rangeNat.go k [k] := rfl
      _ = rangeNat k ++ [k] := hgo k [k]
  have hsum_eq : ∀ (n : Nat) (h : Nat → Nat),
      (rangeNat n).foldl (fun acc w => acc + h w) 0 =
      (List.finRange n).foldl (fun acc (w : Fin n) => acc + h w.val) 0 := by
    intro n h
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [hrange_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_finRange]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik])]
            simp [Fin.castSucc]
          · have heqi : i = k := by simp at hi1; omega
            subst heqi
            rw [List.getElem_append_right (by simp)]
            simp [Fin.last]
      rw [hfr, List.foldl_append, List.foldl_map]
      simp [Fin.castSucc, Fin.last]
  rw [hsum_eq n₁ h₁, hsum_eq n₂ h₂]
  have hperm : ((List.finRange n₁).map f).Perm (List.finRange n₂) := by
    rw [List.perm_iff_count]
    intro y
    have hnodup_map : ∀ {α β : Type} (φ : α → β) (l : List α),
        (∀ a b, φ a = φ b → a = b) → l.Nodup → (l.map φ).Nodup := by
      intro α β φ l hinj hnd
      induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hxy⟩
        exact hnd.1 (hinj y x hxy ▸ hy)
    have hnodup1 : ((List.finRange n₁).map f).Nodup := by
      apply hnodup_map f (List.finRange n₁) _ (List.nodup_finRange n₁)
      intro a b hab
      have := congrArg g hab
      rw [hfg a, hfg b] at this
      exact this
    have hmem1 : y ∈ (List.finRange n₁).map f := by
      rw [List.mem_map]
      exact ⟨g y, List.mem_finRange (g y), hgf y⟩
    have hnodup2 : (List.finRange n₂).Nodup := List.nodup_finRange n₂
    have hmem2 : y ∈ List.finRange n₂ := List.mem_finRange y
    rw [List.Nodup.count hnodup1, List.Nodup.count hnodup2]
    simp [hmem1, hmem2]
  have hfold_perm : ∀ {α : Type} (l₁ l₂ : List α) (φ : α → Nat),
      l₁.Perm l₂ →
      l₁.foldl (fun acc x => acc + φ x) 0 = l₂.foldl (fun acc x => acc + φ x) 0 := by
    intro α l₁ l₂ φ hp
    have hinit : ∀ (l : List α) (a : Nat),
        l.foldl (fun acc x => acc + φ x) a = a + l.foldl (fun acc x => acc + φ x) 0 := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (a + φ x), ih (φ x), Nat.add_assoc]
    induction hp with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hinit _ (φ x), hinit _ (φ x), ih]
    | swap x y l =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hinit l (φ y + φ x), hinit l (φ x + φ y), Nat.add_comm (φ y) (φ x)]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hstep1 :
      (List.finRange n₁).foldl (fun acc (w : Fin n₁) => acc + h₁ w.val) 0 =
      ((List.finRange n₁).map f).foldl (fun acc (w : Fin n₂) => acc + h₂ w.val) 0 := by
    rw [List.foldl_map]
    have hcongr : ∀ (l : List (Fin n₁)) (a : Nat),
        l.foldl (fun acc w => acc + h₁ w.val) a =
        l.foldl (fun acc w => acc + h₂ (f w).val) a := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, heq x]
        exact ih _
    exact hcongr (List.finRange n₁) 0
  rw [hstep1]
  exact hfold_perm _ _ (fun w => h₂ w.val) hperm

theorem IsIsomorphic.preserves_delta {G₁ G₂ : LoopyGraph}
    (f : Fin G₁.n → Fin G₂.n) (g : Fin G₂.n → Fin G₁.n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (hedge : ∀ u v : Fin G₁.n, G₁.edgeMult u.val v.val = G₂.edgeMult (f u).val (f v).val)
    (u : Fin G₁.n) :
    G₁.delta u.val = G₂.delta (f u).val :=
  foldl_sum_fin_bijection f g hfg hgf
    (fun w => G₁.edgeMult u.val w)
    (fun w => G₂.edgeMult (f u).val w)
    (fun w => hedge u w)

/-! ## 4. Literal Loopy Deletion–Contraction (`L_G`, Definition 1.1) -/

/-- Monomial `t^d * ∏_{r ∈ xs} x_r` with `xs` sorted ascending. -/
abbrev LoopyMon := Nat × List Nat

def remapVertex (lo hi w : Nat) : Nat :=
  if Nat.beq w hi then lo
  else if Nat.blt hi w then w - 1
  else w

def contractStep (lo hi : Nat) (acc : List (Nat × Nat) × List Nat) (e : Nat × Nat) :
    List (Nat × Nat) × List Nat :=
  let ra := remapVertex lo hi e.1
  let rb := remapVertex lo hi e.2
  if Nat.beq ra rb then (acc.1, addAt acc.2 ra 1)
  else ((min ra rb, max ra rb) :: acc.1, acc.2)

/-- Edge contraction: identify endpoints of `(u, v)`.
    If `retainLoop = true`, retain the contracted edge as a new loop (loopy contraction `G / e`);
    if `retainLoop = false`, perform ordinary contraction `G_e`.
    In both cases, edges parallel to `(u, v)` become loops at the merged vertex. -/
def contractEdge (retainLoop : Bool) (G : LoopyGraph) (u v : Nat) (rest : List (Nat × Nat)) :
    LoopyGraph :=
  let lo := min u v
  let hi := max u v
  let n' := G.n - 1
  let loops0 := List.replicate n' 0
  let loops1 := (indexList G.loops).foldl
    (fun acc (w, lw) => addAt acc (remapVertex lo hi w) lw) loops0
  let loops2 := if retainLoop then addAt loops1 lo 1 else loops1
  let (newEdgesRev, loops3) := rest.foldl (contractStep lo hi) ([], loops2)
  { n := n', edges := newEdgesRev.reverse, loops := loops3 }

def scaleT (p : FormalPoly LoopyMon) : FormalPoly LoopyMon :=
  p.map fun ((d, xs), c) => ((d + 1, xs), c)

theorem foldl_contractStep_length (lo hi : Nat) (rest : List (Nat × Nat))
    (es0 : List (Nat × Nat)) (ls0 : List Nat) :
    (rest.foldl (contractStep lo hi) (es0, ls0)).1.length ≤ es0.length + rest.length := by
  induction rest generalizing es0 ls0 with
  | nil => simp
  | cons ab tl ih =>
    simp only [List.foldl_cons, List.length_cons, contractStep]
    split
    · have h := ih es0 (addAt ls0 (remapVertex lo hi ab.1) 1)
      omega
    · have h := ih ((min (remapVertex lo hi ab.1) (remapVertex lo hi ab.2),
                     max (remapVertex lo hi ab.1) (remapVertex lo hi ab.2)) :: es0) ls0
      simp only [List.length_cons] at h
      omega

theorem contractEdge_edges_le (retainLoop : Bool) (G : LoopyGraph) (u v : Nat)
    (rest : List (Nat × Nat)) :
    (contractEdge retainLoop G u v rest).edges.length ≤ rest.length := by
  unfold contractEdge
  simp only [List.length_reverse]
  simpa using foldl_contractStep_length (min u v) (max u v) rest [] _

/-- Structural-recursion evaluator for Definition 1.1 (`L_G = L_{G/e} + t * L_{G-e}`). -/
def loopyPolyFuel : Nat → LoopyGraph → FormalPoly LoopyMon
  | 0, G => [((0, sortNat G.loops), 1)]
  | fuel + 1, G =>
    match G.edges with
    | [] => [((0, sortNat G.loops), 1)]
    | (u, v) :: rest =>
      if u == v then
        loopyPolyFuel fuel { G with edges := rest, loops := addAt G.loops u 1 }
      else
        let gCon := contractEdge true G u v rest
        let gDel := { G with edges := rest }
        addNorm ltLoopyMon (loopyPolyFuel fuel gCon) (scaleT (loopyPolyFuel fuel gDel))

/-- Literal Definition 1.1 of `arXiv:2609.07728v2` (proven below to satisfy the exact
    base case and loopy deletion–contraction recurrence for every graph `G`). -/
def loopyPoly (G : LoopyGraph) : FormalPoly LoopyMon :=
  loopyPolyFuel G.edges.length G

theorem loopyPolyFuel_ge_aux :
    ∀ (k : Nat) (G : LoopyGraph) (fuel : Nat),
      G.edges.length ≤ k → G.edges.length ≤ fuel →
      loopyPolyFuel fuel G = loopyPolyFuel G.edges.length G := by
  intro k
  induction k with
  | zero =>
    intro G fuel hle _
    have hnil : G.edges = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    cases fuel with
    | zero => simp [loopyPolyFuel, hnil]
    | succ f => simp [loopyPolyFuel, hnil]
  | succ k ih =>
    intro G fuel hlek hlef
    cases hE : G.edges with
    | nil =>
      cases fuel with
      | zero => simp [loopyPolyFuel]
      | succ f => simp [loopyPolyFuel, hE]
    | cons uv rest =>
      rcases uv with ⟨u, v⟩
      rw [hE, List.length_cons] at hlek hlef
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [loopyPolyFuel, hE, List.length_cons]
        split
        · have h1 := ih { G with edges := rest, loops := addAt G.loops u 1 } f
            (by simp; omega) (by simp; omega)
          have h2 := ih { G with edges := rest, loops := addAt G.loops u 1 } rest.length
            (by simp; omega) (by simp)
          exact h1.trans h2.symm
        · have hce := contractEdge_edges_le true G u v rest
          have hc1 := ih (contractEdge true G u v rest) f (by omega) (by omega)
          have hc2 := ih (contractEdge true G u v rest) rest.length (by omega) hce
          have hd1 := ih { G with edges := rest } f (by simp; omega) (by simp; omega)
          have hd2 := ih { G with edges := rest } rest.length (by simp; omega) (by simp)
          rw [hc1, ← hc2, hd1, ← hd2]

theorem loopyPolyFuel_eq_loopyPoly (G : LoopyGraph) (fuel : Nat) (h : G.edges.length ≤ fuel) :
    loopyPolyFuel fuel G = loopyPoly G :=
  loopyPolyFuel_ge_aux G.edges.length G fuel (Nat.le_refl _) h

/-- Proof that `loopyPoly` satisfies the exact Definition 1.1 base case:
    for a graph with no non-loop edges, `L_G = ∏_{v ∈ V} x_{ℓ_G(v)}`. -/
theorem loopyPoly_nil (G : LoopyGraph) (h : G.edges = []) :
    loopyPoly G = [((0, sortNat G.loops), 1)] := by
  simp [loopyPoly, h, loopyPolyFuel]

/-- Proof that `loopyPoly` satisfies the exact Definition 1.1 recurrence:
    for any non-loop edge `e = (u, v)`, `L_G = L_{G/e} + t * L_{G-e}`. -/
theorem loopyPoly_cons_nonloop (G : LoopyGraph) (u v : Nat) (rest : List (Nat × Nat))
    (h : G.edges = (u, v) :: rest) (hne : u ≠ v) :
    PolyEq (loopyPoly G)
      (loopyPoly (contractEdge true G u v rest) ++ scaleT (loopyPoly { G with edges := rest })) := by
  intro m
  have hbeq : (u == v) = false := beq_false_of_ne hne
  have hce := contractEdge_edges_le true G u v rest
  have hL : loopyPoly G =
      addNorm ltLoopyMon (loopyPoly (contractEdge true G u v rest))
        (scaleT (loopyPoly { G with edges := rest })) := by
    unfold loopyPoly
    rw [h]
    simp only [List.length_cons, loopyPolyFuel, h, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [loopyPolyFuel_eq_loopyPoly (contractEdge true G u v rest) rest.length hce]
    rfl
  rw [hL, coeff_addNorm, coeff_append]

/-! ## 5. Tutte's Universal V-Function (`V_G`, Eq. 5.1) -/

/-- Monomial `∏_{r ∈ rs} v_r` with `rs` sorted ascending. -/
abbrev VMon := List Nat

def tutteVPolyFuel : Nat → LoopyGraph → FormalPoly VMon
  | 0, G => [(sortNat G.loops, 1)]
  | fuel + 1, G =>
    match G.edges with
    | [] => [(sortNat G.loops, 1)]
    | (u, v) :: rest =>
      if u == v then
        tutteVPolyFuel fuel { G with edges := rest, loops := addAt G.loops u 1 }
      else
        let gCon := contractEdge false G u v rest
        let gDel := { G with edges := rest }
        addNorm ltListNat (tutteVPolyFuel fuel gCon) (tutteVPolyFuel fuel gDel)

/-- Literal Eq. 5.1 of `arXiv:2609.07728v2`:
    `V_G = V_{G_e} + V_{G-e}` (ordinary contraction), multiplicative, `V_{L_r} = v_r`. -/
def tutteVPoly (G : LoopyGraph) : FormalPoly VMon :=
  tutteVPolyFuel G.edges.length G

theorem tutteVPolyFuel_ge_aux :
    ∀ (k : Nat) (G : LoopyGraph) (fuel : Nat),
      G.edges.length ≤ k → G.edges.length ≤ fuel →
      tutteVPolyFuel fuel G = tutteVPolyFuel G.edges.length G := by
  intro k
  induction k with
  | zero =>
    intro G fuel hle _
    have hnil : G.edges = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    cases fuel with
    | zero => simp [tutteVPolyFuel, hnil]
    | succ f => simp [tutteVPolyFuel, hnil]
  | succ k ih =>
    intro G fuel hlek hlef
    cases hE : G.edges with
    | nil =>
      cases fuel with
      | zero => simp [tutteVPolyFuel]
      | succ f => simp [tutteVPolyFuel, hE]
    | cons uv rest =>
      rcases uv with ⟨u, v⟩
      rw [hE, List.length_cons] at hlek hlef
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [tutteVPolyFuel, hE, List.length_cons]
        split
        · have h1 := ih { G with edges := rest, loops := addAt G.loops u 1 } f
            (by simp; omega) (by simp; omega)
          have h2 := ih { G with edges := rest, loops := addAt G.loops u 1 } rest.length
            (by simp; omega) (by simp)
          exact h1.trans h2.symm
        · have hce := contractEdge_edges_le false G u v rest
          have hc1 := ih (contractEdge false G u v rest) f (by omega) (by omega)
          have hc2 := ih (contractEdge false G u v rest) rest.length (by omega) hce
          have hd1 := ih { G with edges := rest } f (by simp; omega) (by simp; omega)
          have hd2 := ih { G with edges := rest } rest.length (by simp; omega) (by simp)
          rw [hc1, ← hc2, hd1, ← hd2]

theorem tutteVPoly_cons_nonloop (G : LoopyGraph) (u v : Nat) (rest : List (Nat × Nat))
    (h : G.edges = (u, v) :: rest) (hne : u ≠ v) :
    PolyEq (tutteVPoly G)
      (tutteVPoly (contractEdge false G u v rest) ++ tutteVPoly { G with edges := rest }) := by
  intro m
  have hbeq : (u == v) = false := beq_false_of_ne hne
  have hce := contractEdge_edges_le false G u v rest
  have hV : tutteVPoly G =
      addNorm ltListNat (tutteVPoly (contractEdge false G u v rest))
        (tutteVPoly { G with edges := rest }) := by
    unfold tutteVPoly
    rw [h]
    simp only [List.length_cons, tutteVPolyFuel, h, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [tutteVPolyFuel_ge_aux _ (contractEdge false G u v rest) rest.length (Nat.le_refl _) hce]
  rw [hV, coeff_addNorm, coeff_append]

/-! ## 6. Spanning-Forest External Activity Expansion (`L_G` Eq. 1.3, `Lhat_G` Def. 6.1, `U_G` Eq. 5.11) -/

/-- Monomial `∏_{(s, r) ∈ ps} u_{s, r}` with `ps` sorted lexicographically. -/
abbrev RefinedMon := List (Nat × Nat)

/-- Monomial `y^j * ∏_{s ∈ ss} z_s` with `ss` sorted ascending. -/
abbrev UMon := Nat × List Nat

def mergeComp (comp : List Nat) (oldC newC : Nat) : List Nat :=
  comp.map fun c => if Nat.beq c oldC then newC else c

/-- Returns `some comp` iff edge subset `F` is acyclic (a spanning forest), where
    `getNat comp v` identifies the connected component of `v` in `(V, F)`. -/
def forestComponents (n : Nat) (F : List (Nat × (Nat × Nat))) : Option (List Nat) :=
  F.foldlM (fun comp (_, (u, v)) =>
    let cu := getNat comp u
    let cv := getNat comp v
    if Nat.beq cu cv then none
    else some (mergeComp comp cv cu)) (rangeNat n)

/-- Connected components of `(V, E)` for an arbitrary edge list `E`. -/
def graphComponents (n : Nat) (E : List (Nat × Nat)) : List Nat :=
  E.foldl (fun comp (u, v) =>
    let cu := getNat comp u
    let cv := getNat comp v
    if Nat.beq cu cv then comp
    else mergeComp comp cv cu) (rangeNat n)

/-- Least-edge external activity test for an omitted non-loop edge `e = (idx, (u, v)) ∉ F`:
    In a forest `F`, `e` is the least edge of the unique cycle in `F ∪ {e}` if and only if
    `u` and `v` lie in the same connected component of `{f ∈ F : idx(f) > idx(e)}`. -/
def isExternallyActive (n : Nat) (F : List (Nat × (Nat × Nat))) (compF : List Nat)
    (e : Nat × (Nat × Nat)) : Bool :=
  let (idx, (u, v)) := e
  if !Nat.beq (getNat compF u) (getNat compF v) then false
  else
    let gtEdges := (F.filter fun f => Nat.blt idx f.1).map Prod.snd
    let compGt := graphComponents n gtEdges
    Nat.beq (getNat compGt u) (getNat compGt v)

/-- For a spanning forest `F` with component assignment `compF`, compute for each
    component `T ∈ c(F)` the pair `(|V(T)|, ε_F(T))`. -/
def forestComponentStats (G : LoopyGraph)
    (F omitted : List (Nat × (Nat × Nat))) (compF : List Nat) : List (Nat × Nat) :=
  let activeEdges := omitted.filter (isExternallyActive G.n F compF)
  let roots := uniqueNats compF
  roots.map fun r =>
    let vSize := countEq compF r
    let loopAct := (indexList G.loops).foldl (fun acc (v, lv) =>
      if Nat.beq (getNat compF v) r then acc + lv else acc) 0
    let nlAct := activeEdges.foldl (fun acc (_, (u, _)) =>
      if Nat.beq (getNat compF u) r then acc + 1 else acc) 0
    (vSize, loopAct + nlAct)

def refinedTerm (G : LoopyGraph) (F omitted : List (Nat × (Nat × Nat))) : FormalPoly RefinedMon :=
  match forestComponents G.n F with
  | none => []
  | some compF => [(sortPairNat (forestComponentStats G F omitted compF), 1)]

def loopyForestTerm (G : LoopyGraph) (F omitted : List (Nat × (Nat × Nat))) : FormalPoly LoopyMon :=
  match forestComponents G.n F with
  | none => []
  | some compF =>
    let stats := forestComponentStats G F omitted compF
    let totEps := stats.foldl (fun s (_, r) => s + r) 0
    let tExp := G.totalEdges - F.length - totEps
    let xIdxs := sortNat (stats.map fun (sz, r) => sz - 1 + r)
    [((tExp, xIdxs), 1)]

def uForestTerm (G : LoopyGraph) (F omitted : List (Nat × (Nat × Nat))) : FormalPoly UMon :=
  match forestComponents G.n F with
  | none => []
  | some compF =>
    let stats := forestComponentStats G F omitted compF
    let totEps := stats.foldl (fun s (_, r) => s + r) 0
    let sizes := sortNat (stats.map Prod.fst)
    [((totEps, sizes), 1)]

/-- Literal Definition 6.1 of `arXiv:2609.07728v2`:
    `Lhat_G(u) = ∑_{F ∈ F(G)} ∏_{T ∈ c(F)} u_{|V(T)|, ε_F(T)}`. -/
def refinedLoopyPoly (G : LoopyGraph) : FormalPoly RefinedMon :=
  treeSplitsPoly ltListPairNat (refinedTerm G) (indexList G.edges) [] []

/-- Literal Theorem 2.2 / Eq. 1.3 spanning-forest expansion of `L_G(t, x)`
    (independent cross-check against `loopyPoly`). -/
def loopyForestPoly (G : LoopyGraph) : FormalPoly LoopyMon :=
  treeSplitsPoly ltLoopyMon (loopyForestTerm G) (indexList G.edges) [] []

/-- Literal Proposition 5.6 / Eq. 5.11 spanning-forest form of `U_G(z, y)`. -/
def uForestPoly (G : LoopyGraph) : FormalPoly UMon :=
  treeSplitsPoly ltLoopyMon (uForestTerm G) (indexList G.edges) [] []

/-! ## 7. Spanning-Subgraph State Sums (`U_G^ext` Eq. 6.4, `U_G` Eq. 5.10) -/

/-- For a spanning subgraph `(V, A)`, compute `(|V(D)|, ν(D))` for each component `D ∈ c(A)`. -/
def subgraphComponentStats (n : Nat) (A : List (Nat × Nat)) : List (Nat × Nat) :=
  let comp := graphComponents n A
  let roots := uniqueNats comp
  roots.map fun r =>
    let vSize := countEq comp r
    let eCount := A.foldl (fun acc (u, _) =>
      if Nat.beq (getNat comp u) r then acc + 1 else acc) 0
    (vSize, eCount + 1 - vSize)

def uExtTerm (n : Nat) (A : List (Nat × Nat)) : FormalPoly RefinedMon :=
  [(sortPairNat (subgraphComponentStats n A), 1)]

def uStateTerms (n : Nat) (A : List (Nat × Nat)) : FormalPoly UMon :=
  let stats := subgraphComponentStats n A
  let sizes := sortNat (stats.map Prod.fst)
  let totNu := stats.foldl (fun s (_, nu) => s + nu) 0
  (rangeNat (totNu + 1)).map fun j =>
    let coef : Int := Int.ofNat (chooseNat totNu j) * negOnePow (totNu - j)
    ((j, sizes), coef)

/-- Literal Eq. 6.4 of `arXiv:2609.07728v2`:
    `U_G^ext(z) = ∑_{A ⊆ E(G)} ∏_{D ∈ c(A)} z_{|V(D)|, ν(D)}`. -/
def uExtPoly (G : LoopyGraph) : FormalPoly RefinedMon :=
  treeSubsetsPoly ltListPairNat (uExtTerm G.n) G.allEdges []

/-- Literal Eq. 5.10 of `arXiv:2609.07728v2`:
    `U_G(z, y) = ∑_{A ⊆ E(G)} (∏_{D ∈ c(A)} z_{|V(D)|}) (y - 1)^{∑ ν(D)}`. -/
def uPoly (G : LoopyGraph) : FormalPoly UMon :=
  treeSubsetsPoly ltLoopyMon (uStateTerms G.n) G.allEdges []

/-! ## 8. Generalized Degree Polynomial (`GD_G`, Eq. 6.8) & Bivariate Ising (`Z`, Eq. 6.10) -/

/-- Monomial `q^{|S|} * r^{e_G(S)} * t^{ϰ_G(S) - e_G(S)}`. -/
abbrev GDMon := Nat × Nat × Nat

/-- Monomial `x^{E(σ)} * y^{M(σ)}` in `ℤ[x^{±1}, y^{±1}]`. -/
abbrev IsingMon := Int × Int

def inSubset (S : List Nat) (v : Nat) : Bool := S.contains v

def gdTerm (allE : List (Nat × Nat)) (S : List Nat) : FormalPoly GDMon :=
  let sz := S.length
  let (eIn, eCross) := allE.foldl (fun (ei, ec) (u, v) =>
    let iu := inSubset S u
    let iv := inSubset S v
    if iu && iv then (ei + 1, ec)
    else if iu || iv then (ei, ec + 1)
    else (ei, ec)) (0, 0)
  [((sz, eIn, eCross), 1)]

def isingTerm (allE : List (Nat × Nat)) (verts : List Nat) (S : List Nat) : FormalPoly IsingMon :=
  let spin (v : Nat) : Int := if inSubset S v then 1 else -1
  let energy : Int := allE.foldl (fun acc (u, v) => acc + spin u * spin v) 0
  let mag : Int := verts.foldl (fun acc v => acc + spin v) 0
  [((energy, mag), 1)]

/-- Literal Eq. 6.8 of `arXiv:2609.07728v2` (Crew's generalized degree polynomial):
    `GD_G(q, r, t) = ∑_{S ⊆ V(G)} q^{|S|} r^{e_G(S)} t^{ϰ_G(S) - e_G(S)}`.
    A loop at `v` has both endpoints at `v`, so it contributes to `e_G(S)` iff `v ∈ S`,
    and never contributes to `ϰ_G(S) - e_G(S)`. -/
def gdPoly (G : LoopyGraph) : FormalPoly GDMon :=
  treeSubsetsPoly ltGDMon (gdTerm G.allEdges) (rangeNat G.n) []

/-- Literal Eq. 6.10 of `arXiv:2609.07728v2` (Andrén–Markström bivariate Ising polynomial):
    `Z(G, x, y) = ∑_{σ : V(G) → {±1}} x^{E(σ)} y^{M(σ)}`, where
    `E(σ) = ∑_{uv ∈ E(G)} σ(u) σ(v)` and `M(σ) = ∑_{v ∈ V(G)} σ(v)`. -/
def isingPoly (G : LoopyGraph) : FormalPoly IsingMon :=
  treeSubsetsPoly ltIsingMon (isingTerm G.allEdges (rangeNat G.n)) (rangeNat G.n) []

/-! ## 9. The Three Minimal Counterexample Pairs -/

/-- Witness 1 (`n = 5`, `m = 8`, 1 double edge, 1 loop): `G1`. -/
def w1G1 : LoopyGraph :=
  { n := 5
    edges := [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 3), (2, 4)]
    loops := [0, 0, 1, 0, 0] }

/-- Witness 1 (`n = 5`, `m = 8`, 1 double edge, 1 loop): `G2`. -/
def w1G2 : LoopyGraph :=
  { n := 5
    edges := [(0, 1), (1, 3), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    loops := [0, 1, 0, 0, 0] }

/-- Witness 2 (`n = 5`, `m = 8`, tree `P_5` with loops `(0,2,1,0,1)`): `G1`. -/
def w2G1 : LoopyGraph :=
  { n := 5
    edges := [(0, 1), (1, 2), (2, 3), (3, 4)]
    loops := [0, 2, 1, 0, 1] }

/-- Witness 2 (`n = 5`, `m = 8`, tree `P_5` with loops `(0,1,0,2,1)`): `G2`. -/
def w2G2 : LoopyGraph :=
  { n := 5
    edges := [(0, 1), (1, 2), (2, 3), (3, 4)]
    loops := [0, 1, 0, 2, 1] }

/-- Witness 3 (`n = 6`, `m = 8`, simple non-loop edges + 1 loop): `G1`. -/
def w3G1 : LoopyGraph :=
  { n := 6
    edges := [(0, 1), (0, 2), (0, 4), (1, 2), (1, 5), (2, 3), (3, 4)]
    loops := [0, 1, 0, 0, 0, 0] }

/-- Witness 3 (`n = 6`, `m = 8`, simple non-loop edges + 1 loop): `G2`. -/
def w3G2 : LoopyGraph :=
  { n := 6
    edges := [(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (3, 4)]
    loops := [0, 0, 0, 1, 0, 0] }

/-! ## 10. Well-Formedness & Non-Isomorphism Proofs -/

theorem w1G1_valid : w1G1.Valid := ⟨rfl, by decide⟩
theorem w1G2_valid : w1G2.Valid := ⟨rfl, by decide⟩
theorem w2G1_valid : w2G1.Valid := ⟨rfl, by decide⟩
theorem w2G2_valid : w2G2.Valid := ⟨rfl, by decide⟩
theorem w3G1_valid : w3G1.Valid := ⟨rfl, by decide⟩
theorem w3G2_valid : w3G2.Valid := ⟨rfl, by decide⟩

/-- Witness 1 non-isomorphism: in `w1G2`, the unique looped vertex (`1`) is adjacent to
    the unique non-loop leaf (`0`); in `w1G1`, the unique looped vertex (`2`) is not. -/
theorem w1_not_iso : ¬ IsIsomorphic w1G1 w1G2 := by
  rintro ⟨f, g, hfg, hgf, hloop, hedge⟩
  have h1 : w1G1.loopAt (g ⟨1, by decide⟩).val = 1 := by
    rw [hloop (g ⟨1, by decide⟩), hgf]; rfl
  have h0 : w1G1.delta (g ⟨0, by decide⟩).val = 1 := by
    rw [IsIsomorphic.preserves_delta f g hfg hgf hedge (g ⟨0, by decide⟩), hgf]; rfl
  have hadj : w1G1.edgeMult (g ⟨1, by decide⟩).val (g ⟨0, by decide⟩).val = 1 := by
    rw [hedge (g ⟨1, by decide⟩) (g ⟨0, by decide⟩), hgf, hgf]; rfl
  have hex : ∃ u v : Fin 5,
      w1G1.loopAt u.val = 1 ∧ w1G1.delta v.val = 1 ∧ w1G1.edgeMult u.val v.val = 1 :=
    ⟨g ⟨1, by decide⟩, g ⟨0, by decide⟩, h1, h0, hadj⟩
  exact absurd hex (by decide)

/-- Witness 2 non-isomorphism: in `w2G1`, the unique vertex with 2 loops (`1`) is adjacent
    to the unique loopless leaf (`0`); in `w2G2`, the unique vertex with 2 loops (`3`) is not. -/
theorem w2_not_iso : ¬ IsIsomorphic w2G1 w2G2 := by
  rintro ⟨f, g, hfg, hgf, hloop, hedge⟩
  have h1 : w2G2.loopAt (f ⟨1, by decide⟩).val = 2 := by
    rw [← hloop ⟨1, by decide⟩]; rfl
  have h0l : w2G2.loopAt (f ⟨0, by decide⟩).val = 0 := by
    rw [← hloop ⟨0, by decide⟩]; rfl
  have h0d : w2G2.delta (f ⟨0, by decide⟩).val = 1 := by
    rw [← IsIsomorphic.preserves_delta f g hfg hgf hedge ⟨0, by decide⟩]; rfl
  have hadj : w2G2.edgeMult (f ⟨1, by decide⟩).val (f ⟨0, by decide⟩).val = 1 := by
    rw [← hedge ⟨1, by decide⟩ ⟨0, by decide⟩]; rfl
  have hex : ∃ u v : Fin 5,
      w2G2.loopAt u.val = 2 ∧ w2G2.loopAt v.val = 0 ∧
      w2G2.delta v.val = 1 ∧ w2G2.edgeMult u.val v.val = 1 :=
    ⟨f ⟨1, by decide⟩, f ⟨0, by decide⟩, h1, h0l, h0d, hadj⟩
  exact absurd hex (by decide)

/-- Witness 3 non-isomorphism: in `w3G1`, the unique looped vertex (`1`) is adjacent to
    the unique non-loop leaf (`5`); in `w3G2`, the unique looped vertex (`3`) is not. -/
theorem w3_not_iso : ¬ IsIsomorphic w3G1 w3G2 := by
  rintro ⟨f, g, hfg, hgf, hloop, hedge⟩
  have h1 : w3G2.loopAt (f ⟨1, by decide⟩).val = 1 := by
    rw [← hloop ⟨1, by decide⟩]; rfl
  have h5 : w3G2.delta (f ⟨5, by decide⟩).val = 1 := by
    rw [← IsIsomorphic.preserves_delta f g hfg hgf hedge ⟨5, by decide⟩]; rfl
  have hadj : w3G2.edgeMult (f ⟨1, by decide⟩).val (f ⟨5, by decide⟩).val = 1 := by
    rw [← hedge ⟨1, by decide⟩ ⟨5, by decide⟩]; rfl
  have hex : ∃ u v : Fin 6,
      w3G2.loopAt u.val = 1 ∧ w3G2.delta v.val = 1 ∧ w3G2.edgeMult u.val v.val = 1 :=
    ⟨f ⟨1, by decide⟩, f ⟨5, by decide⟩, h1, h5, hadj⟩
  exact absurd hex (by decide)

/-! ## 11. Exact Polynomial Equalities and Separations -/

/-! ### Witness 1 (`n = 5`, `m = 8`, 1 double edge, 1 loop) -/

theorem w1_loopy_eq : PolyEq (loopyPoly w1G1) (loopyPoly w1G2) :=
  polyEq_of_eq (by decide)

theorem w1_refined_ne : ¬ PolyEq (refinedLoopyPoly w1G1) (refinedLoopyPoly w1G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 1), (3, 0)]
  rw [refinedLoopyPoly, refinedLoopyPoly, coeff_treeSplitsPoly, coeff_treeSplitsPoly]
  decide

theorem w1_uExt_ne : ¬ PolyEq (uExtPoly w1G1) (uExtPoly w1G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 0), (3, 1)]
  rw [uExtPoly, uExtPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w1_u_ne : ¬ PolyEq (uPoly w1G1) (uPoly w1G2) := by
  apply not_polyEq_of_coeff_ne (1, [1, 1, 3])
  rw [uPoly, uPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w1_tutteV_ne : ¬ PolyEq (tutteVPoly w1G1) (tutteVPoly w1G2) :=
  not_polyEq_of_coeff_ne [0, 0, 2] (by decide)

theorem w1_gd_ne : ¬ PolyEq (gdPoly w1G1) (gdPoly w1G2) := by
  apply not_polyEq_of_coeff_ne (2, 1, 5)
  rw [gdPoly, gdPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

/-! ### Witness 2 (`n = 5`, `m = 8`, `P_5` with loops `(0,2,1,0,1)` vs `(0,1,0,2,1)`) -/

theorem w2_loopy_eq : PolyEq (loopyPoly w2G1) (loopyPoly w2G2) :=
  polyEq_of_eq (by decide)

theorem w2_u_eq : PolyEq (uPoly w2G1) (uPoly w2G2) :=
  polyEq_of_eq (by decide)

theorem w2_refined_ne : ¬ PolyEq (refinedLoopyPoly w2G1) (refinedLoopyPoly w2G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 2), (3, 2)]
  rw [refinedLoopyPoly, refinedLoopyPoly, coeff_treeSplitsPoly, coeff_treeSplitsPoly]
  decide

theorem w2_uExt_ne : ¬ PolyEq (uExtPoly w2G1) (uExtPoly w2G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 0), (3, 1)]
  rw [uExtPoly, uExtPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w2_tutteV_ne : ¬ PolyEq (tutteVPoly w2G1) (tutteVPoly w2G2) :=
  not_polyEq_of_coeff_ne [0, 1, 3] (by decide)

theorem w2_gd_ne : ¬ PolyEq (gdPoly w2G1) (gdPoly w2G2) := by
  apply not_polyEq_of_coeff_ne (2, 2, 3)
  rw [gdPoly, gdPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

/-! ### Witness 3 (`n = 6`, `m = 8`, simple non-loop edges + 1 loop) -/

theorem w3_loopy_eq : PolyEq (loopyPoly w3G1) (loopyPoly w3G2) :=
  polyEq_of_eq (by decide)

theorem w3_refined_ne : ¬ PolyEq (refinedLoopyPoly w3G1) (refinedLoopyPoly w3G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 1), (4, 1)]
  rw [refinedLoopyPoly, refinedLoopyPoly, coeff_treeSplitsPoly, coeff_treeSplitsPoly]
  decide

theorem w3_uExt_ne : ¬ PolyEq (uExtPoly w3G1) (uExtPoly w3G2) := by
  apply not_polyEq_of_coeff_ne [(1, 0), (1, 0), (4, 0)]
  rw [uExtPoly, uExtPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w3_u_ne : ¬ PolyEq (uPoly w3G1) (uPoly w3G2) := by
  apply not_polyEq_of_coeff_ne (1, [1, 2, 3])
  rw [uPoly, uPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w3_tutteV_ne : ¬ PolyEq (tutteVPoly w3G1) (tutteVPoly w3G2) :=
  not_polyEq_of_coeff_ne [0, 0, 2] (by decide)

theorem w3_gd_ne : ¬ PolyEq (gdPoly w3G1) (gdPoly w3G2) := by
  apply not_polyEq_of_coeff_ne (2, 1, 4)
  rw [gdPoly, gdPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

theorem w3_ising_ne : ¬ PolyEq (isingPoly w3G1) (isingPoly w3G2) := by
  apply not_polyEq_of_coeff_ne (-4, -2)
  rw [isingPoly, isingPoly, coeff_treeSubsetsPoly, coeff_treeSubsetsPoly]
  decide

/-! ## 12. Independent Cross-Checks (DC = Forest = Reversed-Order DC; State-Sum U = Forest U) -/

theorem w1G1_dc_eq_forest : PolyEq (loopyPoly w1G1) (loopyForestPoly w1G1) := polyEq_of_eq (by decide)
theorem w1G2_dc_eq_forest : PolyEq (loopyPoly w1G2) (loopyForestPoly w1G2) := polyEq_of_eq (by decide)
theorem w2G1_dc_eq_forest : PolyEq (loopyPoly w2G1) (loopyForestPoly w2G1) := polyEq_of_eq (by decide)
theorem w2G2_dc_eq_forest : PolyEq (loopyPoly w2G2) (loopyForestPoly w2G2) := polyEq_of_eq (by decide)
theorem w3G1_dc_eq_forest : PolyEq (loopyPoly w3G1) (loopyForestPoly w3G1) := polyEq_of_eq (by decide)
theorem w3G2_dc_eq_forest : PolyEq (loopyPoly w3G2) (loopyForestPoly w3G2) := polyEq_of_eq (by decide)

theorem w1G1_dc_eq_rev : PolyEq (loopyPoly w1G1) (loopyPoly w1G1.revEdges) := polyEq_of_eq (by decide)
theorem w2G1_dc_eq_rev : PolyEq (loopyPoly w2G1) (loopyPoly w2G1.revEdges) := polyEq_of_eq (by decide)
theorem w3G1_dc_eq_rev : PolyEq (loopyPoly w3G1) (loopyPoly w3G1.revEdges) := polyEq_of_eq (by decide)

theorem w1G1_u_eq_forest : PolyEq (uPoly w1G1) (uForestPoly w1G1) := polyEq_of_eq (by decide)
theorem w2G1_u_eq_forest : PolyEq (uPoly w2G1) (uForestPoly w2G1) := polyEq_of_eq (by decide)
theorem w3G1_u_eq_forest : PolyEq (uPoly w3G1) (uForestPoly w3G1) := polyEq_of_eq (by decide)

/-! ## 13. Combined Witness Theorems and Closed Problem Refutations -/

/-- Witness 1 (`n = 5`, `m = 8`, 1 double edge, 1 loop): non-isomorphic, same `L_G`,
    distinct `Lhat_G`, `U_G^ext`, `U_G`, `V_G`, and `GD_G`. -/
theorem witness1_main :
    w1G1.Valid ∧ w1G2.Valid ∧
    ¬ IsIsomorphic w1G1 w1G2 ∧
    PolyEq (loopyPoly w1G1) (loopyPoly w1G2) ∧
    ¬ PolyEq (refinedLoopyPoly w1G1) (refinedLoopyPoly w1G2) ∧
    ¬ PolyEq (uExtPoly w1G1) (uExtPoly w1G2) ∧
    ¬ PolyEq (uPoly w1G1) (uPoly w1G2) ∧
    ¬ PolyEq (tutteVPoly w1G1) (tutteVPoly w1G2) ∧
    ¬ PolyEq (gdPoly w1G1) (gdPoly w1G2) :=
  ⟨w1G1_valid, w1G2_valid, w1_not_iso, w1_loopy_eq,
   w1_refined_ne, w1_uExt_ne, w1_u_ne, w1_tutteV_ne, w1_gd_ne⟩

/-- Witness 2 (`n = 5`, `m = 8`, `P_5` with loops): non-isomorphic, same `L_G` AND same `U_G`,
    yet distinct `Lhat_G`, `U_G^ext`, `V_G`, and `GD_G`. -/
theorem witness2_main :
    w2G1.Valid ∧ w2G2.Valid ∧
    ¬ IsIsomorphic w2G1 w2G2 ∧
    PolyEq (loopyPoly w2G1) (loopyPoly w2G2) ∧
    PolyEq (uPoly w2G1) (uPoly w2G2) ∧
    ¬ PolyEq (refinedLoopyPoly w2G1) (refinedLoopyPoly w2G2) ∧
    ¬ PolyEq (uExtPoly w2G1) (uExtPoly w2G2) ∧
    ¬ PolyEq (tutteVPoly w2G1) (tutteVPoly w2G2) ∧
    ¬ PolyEq (gdPoly w2G1) (gdPoly w2G2) :=
  ⟨w2G1_valid, w2G2_valid, w2_not_iso, w2_loopy_eq, w2_u_eq,
   w2_refined_ne, w2_uExt_ne, w2_tutteV_ne, w2_gd_ne⟩

/-- Witness 3 (`n = 6`, `m = 8`, simple non-loop edges + 1 loop): non-isomorphic, same `L_G`,
    distinct `Lhat_G`, `U_G^ext`, `U_G`, `V_G`, `GD_G`, AND bivariate Ising `Z(G, x, y)`. -/
theorem witness3_main :
    w3G1.Valid ∧ w3G2.Valid ∧
    ¬ IsIsomorphic w3G1 w3G2 ∧
    PolyEq (loopyPoly w3G1) (loopyPoly w3G2) ∧
    ¬ PolyEq (refinedLoopyPoly w3G1) (refinedLoopyPoly w3G2) ∧
    ¬ PolyEq (uExtPoly w3G1) (uExtPoly w3G2) ∧
    ¬ PolyEq (uPoly w3G1) (uPoly w3G2) ∧
    ¬ PolyEq (tutteVPoly w3G1) (tutteVPoly w3G2) ∧
    ¬ PolyEq (gdPoly w3G1) (gdPoly w3G2) ∧
    ¬ PolyEq (isingPoly w3G1) (isingPoly w3G2) :=
  ⟨w3G1_valid, w3G2_valid, w3_not_iso, w3_loopy_eq,
   w3_refined_ne, w3_uExt_ne, w3_u_ne, w3_tutteV_ne, w3_gd_ne, w3_ising_ne⟩

/-- Negative resolution of Problem 11.1 (looped case) of arXiv:2609.07728v2:
    `L_G = L_H` does NOT imply `Lhat_G = Lhat_H` when loops are allowed. -/
theorem problem_11_1_looped_false :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (refinedLoopyPoly G₁) (refinedLoopyPoly G₂)) :=
  fun h => w1_refined_ne (h w1G1 w1G2 w1G1_valid w1G2_valid w1_loopy_eq)

/-- Stronger negative resolution via Witness 2 (`P_5` with loops):
    even `L_G = L_H` AND `U_G = U_H` together do NOT imply `Lhat_G = Lhat_H`. -/
theorem problem_11_1_looped_even_with_U_false :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (uPoly G₁) (uPoly G₂) →
        PolyEq (refinedLoopyPoly G₁) (refinedLoopyPoly G₂)) :=
  fun h => w2_refined_ne (h w2G1 w2G2 w2G1_valid w2G2_valid w2_loopy_eq w2_u_eq)

/-- Negative resolution of Problem 11.2 (for graphs with loops) of arXiv:2609.07728v2:
    `L_G` does NOT determine Crew's generalized degree polynomial `GD_G`. -/
theorem problem_11_2_looped_false :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (gdPoly G₁) (gdPoly G₂)) :=
  fun h => w1_gd_ne (h w1G1 w1G2 w1G1_valid w1G2_valid w1_loopy_eq)

/-- `L_G` does NOT determine Tutte's universal V-function `V_G` when loops are allowed. -/
theorem loopy_not_implies_tutteV_looped :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (tutteVPoly G₁) (tutteVPoly G₂)) :=
  fun h => w1_tutteV_ne (h w1G1 w1G2 w1G1_valid w1G2_valid w1_loopy_eq)

/-- `L_G` does NOT determine the ordinary U-polynomial `U_G` when loops are allowed. -/
theorem loopy_not_implies_U_looped :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (uPoly G₁) (uPoly G₂)) :=
  fun h => w1_u_ne (h w1G1 w1G2 w1G1_valid w1G2_valid w1_loopy_eq)

/-- `L_G` does NOT determine the bivariate Ising polynomial `Z(G, x, y)` when loops are allowed. -/
theorem loopy_not_implies_ising_looped :
    ¬ (∀ G₁ G₂ : LoopyGraph, G₁.Valid → G₂.Valid →
        PolyEq (loopyPoly G₁) (loopyPoly G₂) →
        PolyEq (isingPoly G₁) (isingPoly G₂)) :=
  fun h => w3_ising_ne (h w3G1 w3G2 w3G1_valid w3G2_valid w3_loopy_eq)

end LoopyCounterexamples

#print axioms LoopyCounterexamples.loopyPoly_nil
#print axioms LoopyCounterexamples.loopyPoly_cons_nonloop
#print axioms LoopyCounterexamples.tutteVPoly_cons_nonloop
#print axioms LoopyCounterexamples.witness1_main
#print axioms LoopyCounterexamples.witness2_main
#print axioms LoopyCounterexamples.witness3_main
#print axioms LoopyCounterexamples.problem_11_1_looped_false
#print axioms LoopyCounterexamples.problem_11_1_looped_even_with_U_false
#print axioms LoopyCounterexamples.problem_11_2_looped_false
#print axioms LoopyCounterexamples.loopy_not_implies_tutteV_looped
#print axioms LoopyCounterexamples.loopy_not_implies_U_looped
#print axioms LoopyCounterexamples.loopy_not_implies_ising_looped
