/-
  A full-square obstruction to reconfiguration.
  Tested with Lean 4.36.0 and its standard library. No external libraries.
  A board is represented by a list of distinct points in arbitrary order.

  This answers questions 1 and 2 in Section 10 of
  https://rstation.ai/problems/no_three_in_line/papers/80
  For the 32-point start, no path staying at size 30 or above can reach 33.
  A legal set of 34 is given as a comparison. The proof also exhibits
  a 34-move route to a maximum at floor 29, giving exact path deficit 3.
  The final theorem is NoThree.Example17.exact_barrier.

  Data from Achim Flammenkamp's configuration collection
  https://wwwhomes.uni-bielefeld.de/~achim/no3in/download/configurations/
  Start from line 9 of n16_rot4. Compare with line 1 of n17_rct4.
  The route ends at the half-turn of line 255 in n17_iden.
  The hints below supply three disjoint blocking pairs per empty site.
  Each hint, each board and the full implication are kernel checked.
-/
import Std
namespace NoThree
abbrev Pt := Nat × Nat
abbrev Board := List Pt
abbrev Edge := Pt × Pt

def Inside (n : Nat) (p : Pt) : Prop := p.1 < n ∧ p.2 < n

-- Expansion of the zero determinant, with both sides nonnegative.
def OnLine (p a b : Pt) : Prop :=
  p.1 * a.2 + a.1 * b.2 + b.1 * p.2 = p.2 * a.1 + a.2 * b.1 + b.2 * p.1

instance (n : Nat) (p : Pt) : Decidable (Inside n p) := by unfold Inside; infer_instance
instance (p a b : Pt) : Decidable (OnLine p a b) := by unfold OnLine; infer_instance

def Safe (n : Nat) (s : Board) : Prop :=
  s.Nodup ∧ (∀ a ∈ s, Inside n a) ∧
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b

instance (n : Nat) (s : Board) : Decidable (Safe n s) := by unfold Safe; infer_instance

-- These are weaker step conditions than single-point updates.
-- The proof allows *any* deletion or insertion without mixing the two.
-- In particular lists may be reordered.
inductive Path (n floor : Nat) (start : Board) : Board → Prop
  | initial : Safe n start → floor ≤ start.length → Path n floor start start
  | move {u v} : Path n floor start u → Safe n v → floor ≤ v.length →
      (u ⊆ v ∨ v ⊆ u) → Path n floor start v

def ends (ls : List Edge) : Board := ls.flatMap fun e => [e.1, e.2]

def Correct (s : Board) (p : Pt) (ls : List Edge) : Prop :=
  (ends ls).Nodup ∧ ∀ e ∈ ls, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 ∧ OnLine p e.1 e.2

instance (s : Board) (p : Pt) (ls : List Edge) : Decidable (Correct s p ls) := by
  unfold Correct; infer_instance

def Obstructed (n r : Nat) (s : Board) : Prop :=
  ∀ p, Inside n p → p ∈ s ∨ ∃ ls, r ≤ ls.length ∧ Correct s p ls

def absent (s : Board) (e : Edge) : Pt := if e.1 ∈ s then e.2 else e.1

theorem absent_sublist (u : Board) (ls : List Edge) :
    (ls.map (absent u)).Sublist (ends ls) := by
  induction ls with
  | nil => exact List.Sublist.slnil
  | cons e ls ih =>
    change (absent u e :: ls.map (absent u)).Sublist (e.1 :: e.2 :: ends ls)
    unfold absent
    split
    · exact (ih.cons_cons e.2).cons e.1
    · exact (ih.cons e.2).cons_cons e.1

theorem budget {u v s : Board} {n : Nat} {p : Pt}
    (hu : Safe n u) (hv : Safe n v) (huv : u ⊆ v) (hus : u ⊆ s)
    (hp : p ∈ v) (out : p ∉ s) (ls : List Edge) (proof : Correct s p ls) :
    ls.length + u.length ≤ s.length := by
  have h : ∀ q ∈ ls.map (absent u), q ∈ s ∧ q ∉ u := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,b,ne,line⟩ := proof.2 e he
    have na : p ≠ e.1 := fun h => out (h.symm ▸ a)
    have nb : p ≠ e.2 := fun h => out (h.symm ▸ b)
    unfold absent
    split
    · rename_i ha
      exact ⟨b, fun hb => hv.2.2 p hp _ (huv ha) _ (huv hb) na nb ne line⟩
    · rename_i ha
      exact ⟨a,ha⟩
  have d : (ls.map (absent u) ++ u).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(absent_sublist u _).nodup proof.1, hu.1, ?_⟩
    intro a ha b hb hEq
    exact (h a ha).2 (hEq.symm ▸ hb)
  have sub : ls.map (absent u) ++ u ⊆ s := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (h a ha).1
    · exact hus ha
  simpa only [List.length_append, List.length_map] using d.length_le_of_subset sub

theorem cap_path {n r floor : Nat} {s t : Board}
    (witness : Obstructed n r s) (cut : s.length < r + floor)
    (path : Path n floor s t) : t ⊆ s ∧ Safe n t ∧ floor ≤ t.length := by
  induction path with
  | initial hs hsize => exact ⟨fun _ h => h, hs, hsize⟩
  | @move u v _ hv hsize change ih =>
    obtain ⟨hus,hu,large⟩ := ih
    refine ⟨?_,hv,hsize⟩
    rcases change with h|h
    · intro p hp
      have inside := hv.2.1 p hp
      obtain hpS|⟨ls,num,proof⟩ := witness p inside
      · exact hpS
      · by_cases old : p ∈ s
        · exact old
        · have bound := budget hu hv h hus hp old ls proof
          exact False.elim ((Nat.not_le_of_gt cut) (Nat.le_trans (Nat.add_le_add num large) bound))
    · exact List.Subset.trans h hus

theorem cannot_grow {n r floor : Nat} {s t : Board}
    (witness : Obstructed n r s) (cut : s.length < r + floor) (path : Path n floor s t) :
    t.length ≤ s.length := by
  obtain ⟨sub,safe,_⟩ := cap_path witness cut path
  exact safe.1.length_le_of_subset sub

-- Verify only one ordering of each triple.
theorem reverse (p a b : Pt) (h : OnLine p a b) : OnLine p b a := by
  unfold OnLine at *
  simp only [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at h ⊢
  exact h.symm

theorem rotate (p a b : Pt) (h : OnLine p a b) : OnLine a b p := by
  unfold OnLine at *
  simp only [Nat.add_comm, Nat.add_assoc] at h ⊢
  exact h

def crossCheck (p q r : Pt) : Bool :=
  (p.1 * q.2 + q.1 * r.2 + r.1 * p.2 != p.2 * q.1 + q.2 * r.1 + r.2 * p.1)

def clips (p : Pt) : Board → Bool
  | [] => true
  | q::qs => qs.all (crossCheck p q) && clips p qs

def triples : Board → Bool
  | [] => true
  | p::ps => clips p ps && triples ps

theorem clips_correct {s : Board} {p : Pt} (h : clips p s = true) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ OnLine p x y := by
  induction s with
  | nil => simp
  | cons q qs ih =>
    simp only [clips, Bool.and_eq_true, List.all_eq_true] at h
    have excluded : ∀ z ∈ qs, ¬ OnLine p q z := by
      intro z hz
      have ok := h.1 z hz
      simpa only [crossCheck, bne_iff_ne, OnLine] using ok
    intro x hix y hiy ne line
    rcases List.mem_cons.mp hix with rfl|hx
    · rcases List.mem_cons.mp hiy with rfl|hy
      · exact ne rfl
      · exact excluded _ hy line
    · rcases List.mem_cons.mp hiy with rfl|hy
      · exact excluded _ hx (reverse _ _ _ line)
      · exact ih h.2 _ hx _ hy ne line

theorem triples_correct {s : Board} (h : triples s = true) :
    ∀ p ∈ s, ∀ a ∈ s, ∀ b ∈ s, p ≠ a → p ≠ b → a ≠ b → ¬ OnLine p a b := by
  induction s with
  | nil => simp
  | cons q qs ih =>
    simp only [triples, Bool.and_eq_true] at h
    have ex := clips_correct h.1
    intro p hip a hia b hib pa pb ab line
    rcases List.mem_cons.mp hip with rfl|hp
    · exact ex _ ((List.mem_cons.mp hia).resolve_left (Ne.symm pa))
               _ ((List.mem_cons.mp hib).resolve_left (Ne.symm pb)) ab line
    · rcases List.mem_cons.mp hia with rfl|ha
      · exact ex _ ((List.mem_cons.mp hib).resolve_left (Ne.symm ab)) _ hp
             (Ne.symm pb) (rotate _ _ _ line)
      · rcases List.mem_cons.mp hib with rfl|hb
        · exact ex _ hp _ ha pa (rotate _ _ _ (rotate _ _ _ line))
        · exact ih h.2 _ hp _ ha _ hb pa pb ab line

theorem certify {n : Nat} {s : Board}
    (ok : s.Nodup ∧ ∀ x ∈ s, Inside n x) (c : triples s = true) : Safe n s :=
  ⟨ok.1,ok.2,triples_correct c⟩

-- Any row can contain at most two points.
def atHeight (u : Board) (j : Nat) := u.filter (fun p => p.2 == j)

theorem row_bound {u : Board} {n : Nat} (safe : Safe n u) (j : Nat) :
    (atHeight u j).length ≤ 2 := by
  have nd : (atHeight u j).Nodup := safe.1.sublist (List.filter_sublist)
  have take : ∀ x ∈ atHeight u j, x ∈ u ∧ x.2 = j := by
    intro x hx
    simpa [atHeight] using hx
  generalize atHeight u j = row at nd take ⊢
  cases row with
  | nil => simp
  | cons a row =>
    cases row with
    | nil => simp
    | cons b row =>
      cases row with
      | nil => simp
      | cons c row =>
        obtain ⟨ha,ya⟩ := take a (by simp)
        obtain ⟨hb,yb⟩ := take b (by simp)
        obtain ⟨hc,yc⟩ := take c (by simp)
        simp only [List.nodup_cons, List.mem_cons, not_or] at nd
        have line : OnLine a b c := by
          unfold OnLine
          rw [ya,yb,yc]
          ac_rfl
        exact False.elim (safe.2.2 a ha b hb c hc nd.1.1 nd.1.2.1 nd.2.1.1 line)

theorem square_bound {n : Nat} {u : Board} (safe : Safe n u) :
    u.length ≤ 2*n := by
  have bound (rows : List Nat) : (rows.flatMap (atHeight u)).length ≤ 2*rows.length := by
    induction rows with
    | nil => simp
    | cons j rows ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := row_bound safe j
      omega
  have sub : u ⊆ (List.range n).flatMap (atHeight u) := by
    intro p hp
    exact List.mem_flatMap.mpr ⟨p.2, List.mem_range.mpr (safe.2.1 p hp).2,
      by simp [atHeight,hp]⟩
  simpa using Nat.le_trans (safe.1.length_le_of_subset sub) (bound (List.range n))

-- The path used for the upper bound has exactly one insertion or deletion
-- at each step. All boards really do stay at or above the indicated floor.
inductive Walk (n floor : Nat) (s : Board) : Board → Nat → Prop
  | initial : Safe n s → floor ≤ s.length → Walk n floor s s 0
  | insert {u : Board} {k : Nat} (p : Pt) : Walk n floor s u k → p ∉ u →
      Safe n (p::u) → floor ≤ (p::u).length → Walk n floor s (p::u) (k+1)
  | remove {u : Board} {k : Nat} (p : Pt) : Walk n floor s u k → p ∈ u →
      Safe n (u.erase p) → floor ≤ (u.erase p).length → Walk n floor s (u.erase p) (k+1)

theorem Walk.valid {n floor k : Nat} {s u : Board} (w : Walk n floor s u k) :
    Safe n u ∧ floor ≤ u.length := by
  cases w with
  | initial h l => exact ⟨h,l⟩
  | insert _ _ _ h l => exact ⟨h,l⟩
  | remove _ _ _ h l => exact ⟨h,l⟩

theorem insert_one {n floor k : Nat} {s u : Board} (w : Walk n floor s u k)
    (p : Pt) (test : p ∉ u ∧ Inside n p ∧ clips p u = true) :
    Walk n floor s (p::u) (k+1) := by
  obtain ⟨⟨nd, inside, all⟩, len⟩ := w.valid
  apply Walk.insert p w test.1
  · refine ⟨List.nodup_cons.mpr ⟨test.1,nd⟩,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · exact test.2.1
      · exact inside _ old
    · have ex := clips_correct test.2.2
      intro z hiz a hia b hib za zb ab line
      rcases List.mem_cons.mp hiz with rfl|hz
      · exact ex _ ((List.mem_cons.mp hia).resolve_left (Ne.symm za))
                 _ ((List.mem_cons.mp hib).resolve_left (Ne.symm zb)) ab line
      · rcases List.mem_cons.mp hia with rfl|ha
        · exact ex _ ((List.mem_cons.mp hib).resolve_left (Ne.symm ab)) _ hz
               (Ne.symm zb) (rotate _ _ _ line)
        · rcases List.mem_cons.mp hib with rfl|hb
          · exact ex _ hz _ ha za (rotate _ _ _ (rotate _ _ _ line))
          · exact all _ hz _ ha _ hb za zb ab line
  · exact Nat.le_succ_of_le len

theorem remove_one {n floor k : Nat} {s u : Board} (w : Walk n floor s u k)
    (p : Pt) (test : p ∈ u ∧ floor ≤ (u.erase p).length) :
    Walk n floor s (u.erase p) (k+1) := by
  obtain ⟨⟨nd, inside, all⟩, _⟩ := w.valid
  have sub : u.erase p ⊆ u := (List.erase_sublist).subset
  apply Walk.remove p w test.1 _ test.2
  exact ⟨nd.erase p,fun x hx => inside _ (sub hx),
    fun x hx y hy z hz => all _ (sub hx) _ (sub hy) _ (sub hz)⟩

end NoThree

namespace NoThree.Example17

def start : Board := [
  (6,0),(7,0),(9,1),(13,1),(1,2),(4,2),(5,3),(8,3),(5,4),
  (13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),
  (0,9),(14,9),(3,10),(4,10),(2,11),(10,11),(7,12),(10,12),(11,13),
  (14,13),(2,14),(6,14),(8,15),(9,15)]

def larger : Board := [
  (10,0),(13,0),(1,1),(7,1),(5,2),(7,2),(0,3),(12,3),(3,4),
  (5,4),(12,5),(14,5),(0,6),(8,6),(14,7),(15,7),(6,8),(10,8),
  (1,9),(2,9),(8,10),(16,10),(2,11),(4,11),(11,12),(13,12),(4,13),
  (16,13),(9,14),(11,14),(9,15),(15,15),(3,16),(6,16)]



-- Every row contains one entry per column. For an empty cell we give
-- three disjoint pairs of old points collinear with that cell.
def rowCheck (y : Nat) (row : List (List Edge)) : Prop :=
  ∀ x ∈ List.range 17, (x,y) ∈ start ∨
     (3 ≤ (row[x]?.getD []).length ∧ Correct start (x,y) (row[x]?.getD []))

instance (y : Nat) (row : List (List Edge)) : Decidable (rowCheck y row) := by
  unfold rowCheck; infer_instance

theorem byRow (y : Nat) (row : List (List Edge)) (h : rowCheck y row) (x : Nat)
    (bound : x < 17) :
    (x,y) ∈ start ∨ ∃ ls, 3 ≤ ls.length ∧ Correct start (x,y) ls := by
  rcases h x (List.mem_range.mpr bound) with old|cert
  · exact Or.inl old
  · exact Or.inr ⟨_,cert⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def row0 : List (List Edge) := [
  [((6,0),(7,0)),((0,8),(0,9)),((3,7),(6,14))],
  [((6,0),(7,0)),((1,2),(1,6)),((8,3),(15,6))],
  [((6,0),(7,0)),((4,2),(5,3)),((8,3),(12,5))],
  [((6,0),(7,0)),((4,2),(5,4)),((1,6),(0,9))],
  [((6,0),(7,0)),((1,6),(0,8)),((4,2),(4,10))],
  [((6,0),(7,0)),((5,3),(5,4)),((8,3),(14,9))],
  [],
  [],
  [((6,0),(7,0)),((9,1),(15,7)),((5,3),(0,8))],
  [((6,0),(7,0)),((5,3),(1,6)),((13,4),(15,6))],
  [((6,0),(7,0)),((9,1),(3,7)),((5,4),(0,8))],
  [((6,0),(7,0)),((9,1),(5,3)),((11,5),(11,13))],
  [((6,0),(7,0)),((12,5),(12,8)),((8,3),(0,9))],
  [((6,0),(7,0)),((13,1),(13,4)),((5,4),(1,6))],
  [((6,0),(7,0)),((9,1),(4,2)),((13,4),(12,8))],
  [((6,0),(7,0)),((8,3),(1,6)),((15,6),(15,7))],
  [((6,0),(7,0)),((13,4),(7,12)),((12,8),(10,12))]]

theorem cells0 : rowCheck 0 row0 := by decide +kernel

def row1 : List (List Edge) := [
  [((9,1),(13,1)),((4,2),(8,3)),((12,5),(15,6))],
  [((9,1),(13,1)),((1,2),(1,6)),((3,7),(4,10))],
  [((9,1),(13,1)),((5,3),(14,9)),((5,4),(14,13))],
  [((9,1),(13,1)),((4,2),(5,3)),((11,5),(15,7))],
  [((9,1),(13,1)),((7,0),(1,2)),((8,3),(12,5))],
  [((9,1),(13,1)),((6,0),(4,2)),((5,3),(5,4))],
  [((9,1),(13,1)),((7,0),(1,6)),((5,3),(3,7))],
  [((9,1),(13,1)),((6,0),(11,5)),((5,4),(3,7))],
  [((9,1),(13,1)),((7,0),(12,5)),((5,4),(0,9))],
  [],
  [((9,1),(13,1)),((13,4),(15,6)),((12,5),(14,9))],
  [((9,1),(13,1)),((5,4),(1,6)),((13,4),(15,7))],
  [((9,1),(13,1)),((12,5),(12,8)),((3,7),(0,9))],
  [],
  [((9,1),(13,1)),((8,3),(5,4)),((14,9),(14,13))],
  [((9,1),(13,1)),((15,6),(15,7)),((11,5),(2,14))],
  [((9,1),(13,1)),((13,4),(12,5)),((15,7),(14,13))]]

theorem cells1 : rowCheck 1 row1 := by decide +kernel

def row2 : List (List Edge) := [
  [((1,2),(4,2)),((0,8),(0,9)),((12,8),(14,9))],
  [],
  [((1,2),(4,2)),((5,3),(11,5)),((2,11),(2,14))],
  [((1,2),(4,2)),((8,3),(13,4)),((12,5),(15,6))],
  [],
  [((1,2),(4,2)),((5,3),(5,4)),((7,0),(1,6))],
  [((1,2),(4,2)),((7,0),(5,4)),((8,3),(12,5))],
  [((1,2),(4,2)),((9,1),(5,3)),((5,4),(0,9))],
  [((1,2),(4,2)),((6,0),(11,5)),((9,1),(3,7))],
  [((1,2),(4,2)),((13,1),(5,3)),((7,0),(12,5))],
  [((1,2),(4,2)),((7,0),(13,4)),((9,1),(15,7))],
  [((7,0),(9,1)),((1,2),(4,2)),((8,3),(5,4))],
  [((6,0),(9,1)),((1,2),(4,2)),((12,5),(12,8))],
  [((1,2),(4,2)),((13,1),(13,4)),((12,5),(10,11))],
  [((1,2),(4,2)),((14,9),(14,13)),((11,5),(2,14))],
  [((1,2),(4,2)),((13,4),(12,5)),((15,6),(15,7))],
  [((1,2),(4,2)),((13,4),(4,10)),((12,8),(10,11))]]

theorem cells2 : rowCheck 2 row2 := by decide +kernel

def row3 : List (List Edge) := [
  [((5,3),(8,3)),((5,4),(15,6)),((0,8),(0,9))],
  [((5,3),(8,3)),((1,2),(1,6)),((10,12),(11,13))],
  [((5,3),(8,3)),((1,6),(0,9)),((12,8),(14,9))],
  [((6,0),(4,2)),((5,3),(8,3)),((1,2),(5,4))],
  [((5,3),(8,3)),((7,0),(1,6)),((6,0),(0,9))],
  [],
  [((5,3),(8,3)),((12,5),(15,6)),((5,4),(0,9))],
  [((5,3),(8,3)),((1,2),(13,4)),((5,4),(1,6))],
  [],
  [((5,3),(8,3)),((6,0),(11,5)),((12,5),(15,7))],
  [((5,3),(8,3)),((9,1),(11,5)),((7,0),(12,5))],
  [((5,3),(8,3)),((7,0),(15,6)),((9,1),(15,7))],
  [((5,3),(8,3)),((13,1),(11,5)),((13,4),(15,6))],
  [((7,0),(9,1)),((5,3),(8,3)),((13,1),(13,4))],
  [((5,3),(8,3)),((13,4),(12,5)),((11,5),(2,11))],
  [((6,0),(9,1)),((5,3),(8,3)),((13,4),(11,5))],
  [((5,3),(8,3)),((15,6),(14,9)),((10,12),(8,15))]]

theorem cells3 : rowCheck 3 row3 := by decide +kernel

def row4 : List (List Edge) := [
  [((5,4),(13,4)),((0,8),(0,9)),((1,6),(3,10))],
  [((7,0),(4,2)),((13,1),(5,3)),((5,4),(13,4))],
  [((6,0),(4,2)),((5,4),(13,4)),((1,6),(0,8))],
  [((9,1),(5,3)),((5,4),(13,4)),((7,0),(1,6))],
  [((5,4),(13,4)),((5,3),(0,8)),((12,8),(14,9))],
  [],
  [((4,2),(5,3)),((5,4),(13,4)),((9,1),(3,7))],
  [((5,4),(13,4)),((11,5),(15,6)),((9,1),(3,10))],
  [((5,4),(13,4)),((5,3),(11,5)),((1,2),(15,6))],
  [((1,2),(5,3)),((5,4),(13,4)),((12,5),(15,6))],
  [((5,4),(13,4)),((6,0),(11,5)),((8,3),(12,5))],
  [((5,4),(13,4)),((7,0),(12,5)),((11,5),(11,13))],
  [((4,2),(8,3)),((5,4),(13,4)),((6,0),(15,6))],
  [],
  [((5,4),(13,4)),((13,1),(15,7)),((12,8),(10,12))],
  [((7,0),(9,1)),((1,2),(8,3)),((5,4),(13,4))],
  [((5,4),(13,4)),((12,5),(0,8)),((4,10),(2,11))]]

theorem cells4 : rowCheck 4 row4 := by decide +kernel

def row5 : List (List Edge) := [
  [((11,5),(12,5)),((0,8),(0,9)),((1,6),(7,12))],
  [((6,0),(4,2)),((9,1),(5,3)),((11,5),(12,5))],
  [((8,3),(5,4)),((11,5),(12,5)),((7,0),(1,6))],
  [((13,1),(8,3)),((11,5),(12,5)),((5,4),(1,6))],
  [((11,5),(12,5)),((5,3),(3,7)),((5,4),(0,9))],
  [((5,3),(5,4)),((11,5),(12,5)),((9,1),(3,7))],
  [((11,5),(12,5)),((3,7),(0,9)),((12,8),(14,9))],
  [((4,2),(5,3)),((9,1),(8,3)),((1,2),(5,4))],
  [((11,5),(12,5)),((4,2),(12,8)),((5,3),(14,9))],
  [((11,5),(12,5)),((3,7),(0,8)),((13,1),(4,10))],
  [((11,5),(12,5)),((5,4),(15,6)),((5,3),(15,7))],
  [],
  [],
  [((1,2),(5,3)),((13,1),(13,4)),((11,5),(12,5))],
  [((11,5),(12,5)),((13,4),(15,6)),((4,10),(2,11))],
  [((11,5),(12,5)),((15,6),(15,7)),((12,8),(6,14))],
  [((4,2),(8,3)),((11,5),(12,5)),((15,7),(14,9))]]

theorem cells5 : rowCheck 5 row5 := by decide +kernel

def row6 : List (List Edge) := [
  [((6,0),(4,2)),((1,6),(15,6)),((0,8),(0,9))],
  [],
  [((1,6),(15,6)),((5,3),(0,8)),((6,0),(0,9))],
  [((7,0),(5,3)),((1,6),(15,6)),((5,4),(0,9))],
  [((6,0),(5,3)),((7,0),(5,4)),((1,6),(15,6))],
  [((5,3),(5,4)),((1,6),(15,6)),((1,2),(10,11))],
  [((4,2),(5,4)),((1,6),(15,6)),((3,7),(0,8))],
  [((1,6),(15,6)),((11,5),(3,7)),((3,10),(2,11))],
  [((4,2),(5,3)),((1,6),(15,6)),((12,5),(0,8))],
  [((7,0),(8,3)),((1,2),(5,4)),((13,4),(11,5))],
  [((6,0),(8,3)),((1,6),(15,6)),((13,4),(4,10))],
  [((13,4),(12,5)),((1,6),(15,6)),((8,3),(14,9))],
  [((6,0),(11,5)),((1,6),(15,6)),((12,5),(12,8))],
  [((13,1),(13,4)),((7,0),(12,5)),((1,6),(15,6))],
  [((5,3),(11,5)),((8,3),(12,5)),((1,6),(15,6))],
  [],
  [((7,0),(13,4)),((1,6),(15,6)),((15,7),(10,12))]]

theorem cells6 : rowCheck 6 row6 := by decide +kernel

def row7 : List (List Edge) := [
  [((7,0),(1,6)),((3,7),(15,7)),((0,8),(0,9))],
  [((9,1),(5,4)),((1,2),(1,6)),((3,7),(15,7))],
  [((3,7),(15,7)),((5,4),(0,9)),((1,6),(7,12))],
  [],
  [((3,7),(15,7)),((12,5),(0,8)),((5,4),(3,10))],
  [((5,3),(5,4)),((3,7),(15,7)),((9,1),(3,10))],
  [((9,1),(8,3)),((3,7),(15,7)),((12,5),(0,9))],
  [((13,4),(11,5)),((3,7),(15,7)),((13,1),(4,10))],
  [((3,7),(15,7)),((13,4),(3,10)),((11,5),(2,11))],
  [((4,2),(5,3)),((3,7),(15,7)),((8,3),(10,11))],
  [((13,1),(11,5)),((13,4),(12,5)),((3,7),(15,7))],
  [((1,2),(5,4)),((3,7),(15,7)),((5,3),(14,9))],
  [((9,1),(11,5)),((3,7),(15,7)),((12,5),(12,8))],
  [((13,1),(13,4)),((6,0),(11,5)),((3,7),(15,7))],
  [((8,3),(11,5)),((7,0),(12,5)),((3,7),(15,7))],
  [],
  [((8,3),(12,5)),((13,4),(15,6)),((3,7),(15,7))]]

theorem cells7 : rowCheck 7 row7 := by decide +kernel

def row8 : List (List Edge) := [
  [],
  [((1,2),(1,6)),((0,8),(12,8)),((5,4),(0,9))],
  [((9,1),(3,7)),((0,8),(12,8)),((1,6),(3,10))],
  [((7,0),(5,4)),((0,8),(12,8)),((12,5),(0,9))],
  [((6,0),(5,4)),((0,8),(12,8)),((4,2),(4,10))],
  [((5,3),(5,4)),((13,4),(11,5)),((1,6),(3,7))],
  [((0,8),(12,8)),((13,1),(4,10)),((5,4),(7,12))],
  [((4,2),(5,4)),((0,8),(12,8)),((13,4),(4,10))],
  [((0,8),(12,8)),((4,10),(2,11)),((4,2),(10,11))],
  [((13,4),(12,5)),((0,8),(12,8)),((15,6),(3,10))],
  [((4,2),(5,3)),((0,8),(12,8)),((13,4),(7,12))],
  [((0,8),(12,8)),((15,7),(3,10)),((12,5),(10,11))],
  [],
  [((1,2),(5,4)),((13,1),(13,4)),((0,8),(12,8))],
  [((6,0),(11,5)),((0,8),(12,8)),((15,7),(10,12))],
  [((7,0),(12,5)),((15,6),(15,7)),((0,8),(12,8))],
  [((9,1),(15,7)),((0,8),(12,8)),((14,9),(10,11))]]

theorem cells8 : rowCheck 8 row8 := by decide +kernel

def row9 : List (List Edge) := [
  [],
  [((7,0),(5,3)),((1,2),(1,6)),((9,1),(3,7))],
  [((5,3),(3,7)),((0,9),(14,9)),((0,8),(4,10))],
  [((6,0),(5,3)),((13,4),(11,5)),((0,9),(14,9))],
  [((0,9),(14,9)),((4,2),(4,10)),((3,10),(2,11))],
  [((9,1),(8,3)),((5,3),(5,4)),((0,9),(14,9))],
  [((0,9),(14,9)),((15,6),(3,10)),((4,10),(2,11))],
  [((1,6),(3,7)),((0,9),(14,9)),((15,7),(3,10))],
  [((13,4),(12,5)),((0,9),(14,9)),((12,8),(4,10))],
  [((13,1),(11,5)),((15,7),(12,8)),((0,9),(14,9))],
  [((7,0),(8,3)),((0,9),(14,9)),((10,11),(10,12))],
  [((4,2),(5,3)),((13,1),(12,5)),((0,9),(14,9))],
  [((6,0),(8,3)),((12,5),(12,8)),((0,9),(14,9))],
  [((13,1),(13,4)),((9,1),(11,5)),((0,9),(14,9))],
  [],
  [((1,2),(5,4)),((6,0),(11,5)),((9,1),(12,5))],
  [((7,0),(12,5)),((0,9),(14,9)),((10,11),(7,12))]]

theorem cells9 : rowCheck 9 row9 := by decide +kernel

def row10 : List (List Edge) := [
  [((9,1),(3,7)),((0,8),(0,9)),((3,10),(4,10))],
  [((13,4),(11,5)),((1,2),(1,6)),((5,4),(3,7))],
  [((7,0),(5,4)),((3,10),(4,10)),((10,12),(14,13))],
  [],
  [],
  [((5,3),(5,4)),((3,10),(4,10)),((0,9),(10,11))],
  [((15,7),(12,8)),((3,10),(4,10)),((11,5),(2,14))],
  [((13,4),(12,5)),((3,10),(4,10)),((7,0),(7,12))],
  [((4,2),(5,4)),((3,10),(4,10)),((14,9),(2,11))],
  [((1,6),(3,7)),((15,6),(12,8)),((3,10),(4,10))],
  [((3,10),(4,10)),((10,11),(10,12)),((12,8),(6,14))],
  [((3,10),(4,10)),((15,6),(10,11)),((12,8),(10,12))],
  [((4,2),(5,3)),((12,5),(12,8)),((3,10),(4,10))],
  [((13,1),(13,4)),((3,10),(4,10)),((10,11),(7,12))],
  [((3,10),(4,10)),((14,9),(14,13)),((10,12),(6,14))],
  [((7,0),(11,5)),((15,6),(15,7)),((8,3),(14,9))],
  [((6,0),(11,5)),((13,1),(15,7)),((12,8),(14,9))]]

theorem cells10 : rowCheck 10 row10 := by decide +kernel

def row11 : List (List Edge) := [
  [((0,8),(0,9)),((15,6),(3,10)),((12,8),(4,10))],
  [((1,2),(1,6)),((5,3),(3,7)),((2,11),(10,11))],
  [],
  [((15,7),(12,8)),((3,7),(3,10)),((13,1),(4,10))],
  [((9,1),(8,3)),((4,2),(4,10)),((2,11),(10,11))],
  [((5,3),(5,4)),((2,11),(10,11)),((3,10),(7,12))],
  [((13,4),(12,5)),((0,9),(3,10)),((0,8),(4,10))],
  [((2,11),(10,11)),((7,0),(7,12)),((4,10),(10,12))],
  [((13,1),(11,5)),((0,9),(4,10)),((2,11),(10,11))],
  [((2,11),(10,11)),((10,12),(11,13)),((12,8),(6,14))],
  [],
  [((1,6),(3,7)),((2,11),(10,11)),((15,7),(10,12))],
  [((12,5),(12,8)),((2,11),(10,11)),((5,4),(14,13))],
  [((4,2),(5,3)),((13,1),(13,4)),((11,5),(12,8))],
  [((9,1),(11,5)),((2,11),(10,11)),((14,9),(14,13))],
  [((15,6),(15,7)),((12,5),(14,9)),((2,11),(10,11))],
  [((4,2),(12,8)),((8,3),(14,9)),((2,11),(10,11))]]

theorem cells11 : rowCheck 11 row11 := by decide +kernel

def row12 : List (List Edge) := [
  [((15,7),(12,8)),((0,8),(0,9)),((4,10),(2,11))],
  [((7,0),(5,4)),((1,2),(1,6)),((13,4),(4,10))],
  [((6,0),(5,3)),((4,2),(3,7)),((13,1),(4,10))],
  [((6,0),(5,4)),((3,7),(3,10)),((0,9),(2,11))],
  [((1,6),(3,10)),((4,2),(4,10)),((7,12),(10,12))],
  [((5,3),(5,4)),((13,4),(12,5)),((1,2),(3,7))],
  [((15,6),(12,8)),((0,8),(3,10)),((7,12),(10,12))],
  [],
  [((0,8),(4,10)),((14,9),(10,11)),((7,12),(10,12))],
  [((4,2),(5,4)),((0,9),(3,10)),((15,6),(10,11))],
  [],
  [((7,0),(8,3)),((13,4),(12,8)),((1,2),(10,11))],
  [((12,5),(12,8)),((0,9),(4,10)),((7,12),(10,12))],
  [((13,1),(13,4)),((1,6),(3,7)),((15,6),(14,9))],
  [((4,2),(5,3)),((6,0),(8,3)),((7,12),(10,12))],
  [((15,6),(15,7)),((6,0),(12,8)),((0,9),(10,11))],
  [((4,10),(10,11)),((7,12),(10,12)),((11,13),(6,14))]]

theorem cells12 : rowCheck 12 row12 := by decide +kernel

def row13 : List (List Edge) := [
  [((5,3),(3,7)),((0,8),(0,9)),((3,10),(2,11))],
  [((1,2),(1,6)),((9,1),(3,10)),((13,1),(4,10))],
  [((5,4),(3,10)),((11,13),(14,13)),((2,11),(2,14))],
  [((9,1),(8,3)),((3,7),(3,10)),((11,13),(14,13))],
  [((13,4),(12,5)),((4,2),(4,10)),((0,9),(2,11))],
  [((5,3),(5,4)),((3,7),(4,10)),((11,13),(14,13))],
  [((14,9),(10,11)),((11,13),(14,13)),((10,12),(2,14))],
  [((13,1),(11,5)),((7,0),(7,12)),((11,13),(14,13))],
  [((15,6),(10,11)),((1,6),(7,12)),((11,13),(14,13))],
  [((3,10),(7,12)),((15,7),(10,12)),((11,13),(14,13))],
  [((13,1),(12,5)),((0,8),(4,10)),((10,11),(10,12))],
  [],
  [((12,5),(12,8)),((15,7),(14,9)),((0,9),(3,10))],
  [((13,1),(13,4)),((4,10),(10,12)),((11,13),(14,13))],
  [],
  [((4,2),(5,3)),((9,1),(11,5)),((1,6),(3,7))],
  [((8,3),(12,8)),((12,5),(14,9)),((0,9),(4,10))]]

theorem cells13 : rowCheck 13 row13 := by decide +kernel

def row14 : List (List Edge) := [
  [((7,0),(5,4)),((6,0),(3,7)),((0,8),(0,9))],
  [((1,2),(1,6)),((10,11),(7,12)),((2,14),(6,14))],
  [],
  [((13,4),(12,5)),((15,6),(12,8)),((3,7),(3,10))],
  [((1,2),(3,10)),((4,2),(4,10)),((0,8),(2,11))],
  [((5,3),(5,4)),((1,6),(3,10)),((0,9),(2,11))],
  [],
  [((1,6),(4,10)),((15,6),(10,11)),((7,0),(7,12))],
  [((12,8),(10,11)),((15,7),(10,12)),((2,14),(6,14))],
  [((0,8),(3,10)),((12,5),(10,11)),((1,6),(7,12))],
  [((4,2),(5,4)),((4,10),(7,12)),((10,11),(10,12))],
  [((3,10),(7,12)),((11,5),(11,13)),((2,14),(6,14))],
  [((12,5),(12,8)),((0,8),(4,10)),((4,2),(10,11))],
  [((13,1),(13,4)),((1,2),(10,11)),((1,6),(10,12))],
  [((11,5),(12,8)),((14,9),(14,13)),((2,14),(6,14))],
  [((15,6),(15,7)),((13,4),(14,9)),((0,9),(3,10))],
  [((4,2),(5,3)),((4,10),(10,12)),((10,11),(14,13))]]

theorem cells14 : rowCheck 14 row14 := by decide +kernel

def row15 : List (List Edge) := [
  [((0,8),(0,9)),((14,9),(7,12)),((8,15),(9,15))],
  [((6,0),(5,3)),((1,2),(1,6)),((7,0),(3,10))],
  [((9,1),(8,3)),((13,4),(12,5)),((14,9),(10,11))],
  [((3,7),(3,10)),((6,0),(4,10)),((15,6),(7,12))],
  [((4,2),(4,10)),((10,12),(6,14)),((8,15),(9,15))],
  [((5,3),(5,4)),((15,7),(10,11)),((12,8),(6,14))],
  [((13,1),(11,5)),((0,9),(2,11)),((15,6),(10,11))],
  [((7,0),(7,12)),((15,7),(10,12)),((0,8),(6,14))],
  [],
  [],
  [((1,6),(7,12)),((10,11),(10,12)),((8,15),(9,15))],
  [((13,1),(12,8)),((15,7),(14,9)),((8,3),(10,11))],
  [((7,0),(8,3)),((12,5),(12,8)),((15,6),(14,9))],
  [((13,1),(13,4)),((3,10),(7,12)),((10,12),(11,13))],
  [((0,8),(4,10)),((1,2),(10,11)),((0,9),(7,12))],
  [((15,6),(15,7)),((9,1),(12,8)),((8,15),(9,15))],
  [((6,0),(8,3)),((9,1),(11,5)),((5,4),(14,13))]]

theorem cells15 : rowCheck 15 row15 := by decide +kernel

def row16 : List (List Edge) := [
  [((15,6),(12,8)),((0,8),(0,9)),((14,9),(10,11))],
  [((13,4),(12,5)),((1,2),(1,6)),((5,4),(3,10))],
  [((6,0),(5,4)),((12,8),(7,12)),((2,11),(2,14))],
  [((3,7),(3,10)),((5,4),(4,10)),((1,6),(2,11))],
  [((4,2),(4,10)),((13,4),(7,12)),((12,8),(6,14))],
  [((5,3),(5,4)),((15,6),(10,11)),((7,12),(6,14))],
  [((1,6),(3,10)),((3,7),(4,10)),((15,7),(10,12))],
  [((0,9),(2,11)),((7,0),(7,12)),((4,10),(6,14))],
  [((5,4),(7,12)),((12,8),(10,12)),((0,8),(6,14))],
  [((15,7),(11,13)),((3,10),(8,15)),((9,1),(9,15))],
  [((13,4),(12,8)),((10,11),(10,12)),((6,14),(8,15))],
  [((4,2),(5,4)),((1,6),(7,12)),((7,0),(10,12))],
  [((12,5),(12,8)),((0,8),(3,10)),((6,14),(9,15))],
  [((13,1),(13,4)),((4,10),(7,12)),((5,4),(11,13))],
  [((0,8),(7,12)),((10,12),(11,13)),((14,9),(14,13))],
  [((15,6),(15,7)),((1,2),(10,11)),((3,10),(7,12))],
  [((0,8),(4,10)),((1,6),(10,12)),((2,14),(9,15))]]

theorem cells16 : rowCheck 16 row16 := by decide +kernel

theorem block : Obstructed 17 3 start := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x < 17 at hx
  change y < 17 at hy
  cases y with
  | zero => exact byRow 0 row0 cells0 x hx
  | succ y =>
    cases y with
    | zero => exact byRow 1 row1 cells1 x hx
    | succ y =>
      cases y with
      | zero => exact byRow 2 row2 cells2 x hx
      | succ y =>
        cases y with
        | zero => exact byRow 3 row3 cells3 x hx
        | succ y =>
          cases y with
          | zero => exact byRow 4 row4 cells4 x hx
          | succ y =>
            cases y with
            | zero => exact byRow 5 row5 cells5 x hx
            | succ y =>
              cases y with
              | zero => exact byRow 6 row6 cells6 x hx
              | succ y =>
                cases y with
                | zero => exact byRow 7 row7 cells7 x hx
                | succ y =>
                  cases y with
                  | zero => exact byRow 8 row8 cells8 x hx
                  | succ y =>
                    cases y with
                    | zero => exact byRow 9 row9 cells9 x hx
                    | succ y =>
                      cases y with
                      | zero => exact byRow 10 row10 cells10 x hx
                      | succ y =>
                        cases y with
                        | zero => exact byRow 11 row11 cells11 x hx
                        | succ y =>
                          cases y with
                          | zero => exact byRow 12 row12 cells12 x hx
                          | succ y =>
                            cases y with
                            | zero => exact byRow 13 row13 cells13 x hx
                            | succ y =>
                              cases y with
                              | zero => exact byRow 14 row14 cells14 x hx
                              | succ y =>
                                cases y with
                                | zero => exact byRow 15 row15 cells15 x hx
                                | succ y =>
                                  cases y with
                                  | zero => exact byRow 16 row16 cells16 x hx
                                  | succ y =>
                                    omega


theorem certStart : Safe 17 start := certify (by decide +kernel) (by decide +kernel)
theorem certLarger : Safe 17 larger := certify (by decide +kernel) (by decide +kernel)

theorem checked : Safe 17 start ∧ Safe 17 larger ∧ Obstructed 17 3 start :=
  ⟨certStart, certLarger, block⟩

set_option maxRecDepth 4096 in
theorem example_17 :
    Safe 17 start ∧ start.length = 32 ∧
    Safe 17 larger ∧ larger.length = 34 ∧
    ∀ finish : Board, Path 17 30 start finish → finish.length ≤ 32 := by
  obtain ⟨hs,ht,hg⟩ := checked
  refine ⟨hs,rfl,ht,rfl,?_⟩
  exact fun _ path => cannot_grow hg (show 32 < 3 + 30 by decide) path


-- A path to another maximum. For clarity, each position is displayed
-- in full. Definitions alone give no evidence of safety. The theorems
-- immediately after them certify the individual transitions.
theorem route0 : Walk 17 29 start start 0 := Walk.initial certStart (by decide)

def state1 : Board := [
  (6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),(5,4),(13,4),
  (11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(0,9),
  (14,9),(3,10),(4,10),(2,11),(10,11),(7,12),(10,12),(11,13),(14,13),
  (2,14),(6,14),(8,15),(9,15)]

theorem route1 : Walk 17 29 start state1 1 :=
  remove_one route0 (1, 2) (by decide +kernel)

def state2 : Board := [
  (6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),(5,4),(13,4),
  (11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(0,9),
  (14,9),(3,10),(2,11),(10,11),(7,12),(10,12),(11,13),(14,13),(2,14),
  (6,14),(8,15),(9,15)]

theorem route2 : Walk 17 29 start state2 2 :=
  remove_one route1 (4, 10) (by decide +kernel)

def state3 : Board := [
  (6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),(5,4),(13,4),
  (11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(0,9),
  (14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),(2,14),(6,14),
  (8,15),(9,15)]

theorem route3 : Walk 17 29 start state3 3 :=
  remove_one route2 (10, 11) (by decide +kernel)

def state4 : Board := [
  (16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),(5,4),
  (13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),
  (0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),(2,14),
  (6,14),(8,15),(9,15)]

theorem route4 : Walk 17 29 start state4 4 :=
  insert_one route3 (16, 2) (by decide +kernel)

def state5 : Board := [
  (16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),(5,4),
  (13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),
  (0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),(2,14),
  (8,15),(9,15)]

theorem route5 : Walk 17 29 start state5 5 :=
  remove_one route4 (6, 14) (by decide +kernel)

def state6 : Board := [
  (1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),
  (5,4),(13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),
  (12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),
  (2,14),(8,15),(9,15)]

theorem route6 : Walk 17 29 start state6 6 :=
  insert_one route5 (1, 14) (by decide +kernel)

def state7 : Board := [
  (1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),(8,3),
  (5,4),(13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),
  (12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route7 : Walk 17 29 start state7 7 :=
  remove_one route6 (8, 15) (by decide +kernel)

def state8 : Board := [
  (4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),
  (8,3),(5,4),(13,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),
  (0,8),(12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route8 : Walk 17 29 start state8 8 :=
  insert_one route7 (4, 15) (by decide +kernel)

def state9 : Board := [
  (4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),(5,3),
  (8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),(0,8),
  (12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route9 : Walk 17 29 start state9 9 :=
  remove_one route8 (13, 4) (by decide +kernel)

def state10 : Board := [
  (10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),
  (5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),
  (0,8),(12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(10,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route10 : Walk 17 29 start state10 10 :=
  insert_one route9 (10, 16) (by decide +kernel)

def state11 : Board := [
  (10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),(4,2),
  (5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),(15,7),
  (0,8),(12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route11 : Walk 17 29 start state11 11 :=
  remove_one route10 (10, 12) (by decide +kernel)

def state12 : Board := [
  (16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),
  (4,2),(5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),
  (15,7),(0,8),(12,8),(0,9),(14,9),(3,10),(2,11),(7,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route12 : Walk 17 29 start state12 12 :=
  insert_one route11 (16, 12) (by decide +kernel)

def state13 : Board := [
  (16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(9,1),(13,1),
  (4,2),(5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),
  (15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route13 : Walk 17 29 start state13 13 :=
  remove_one route12 (0, 9) (by decide +kernel)

def state14 : Board := [
  (8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(9,1),
  (13,1),(4,2),(5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),
  (3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route14 : Walk 17 29 start state14 14 :=
  insert_one route13 (8, 9) (by decide +kernel)

def state15 : Board := [
  (8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),(13,1),
  (4,2),(5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),(3,7),
  (15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route15 : Walk 17 29 start state15 15 :=
  remove_one route14 (9, 1) (by decide +kernel)

def state16 : Board := [
  (0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),
  (13,1),(4,2),(5,3),(8,3),(5,4),(11,5),(12,5),(1,6),(15,6),
  (3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route16 : Walk 17 29 start state16 16 :=
  insert_one route15 (0, 10) (by decide +kernel)

def state17 : Board := [
  (0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(7,0),
  (13,1),(4,2),(5,3),(8,3),(5,4),(11,5),(1,6),(15,6),(3,7),
  (15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),(14,13),
  (2,14),(9,15)]

theorem route17 : Walk 17 29 start state17 17 :=
  remove_one route16 (12, 5) (by decide +kernel)

def state18 : Board := [
  (10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),
  (7,0),(13,1),(4,2),(5,3),(8,3),(5,4),(11,5),(1,6),(15,6),
  (3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route18 : Walk 17 29 start state18 18 :=
  insert_one route17 (10, 1) (by decide +kernel)

def state19 : Board := [
  (13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),
  (6,0),(7,0),(13,1),(4,2),(5,3),(8,3),(5,4),(11,5),(1,6),
  (15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),
  (11,13),(14,13),(2,14),(9,15)]

theorem route19 : Walk 17 29 start state19 19 :=
  insert_one route18 (13, 5) (by decide +kernel)

def state20 : Board := [
  (13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),
  (6,0),(7,0),(13,1),(5,3),(8,3),(5,4),(11,5),(1,6),(15,6),
  (3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),(11,13),
  (14,13),(2,14),(9,15)]

theorem route20 : Walk 17 29 start state20 20 :=
  remove_one route19 (4, 2) (by decide +kernel)

def state21 : Board := [
  (4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),
  (16,2),(6,0),(7,0),(13,1),(5,3),(8,3),(5,4),(11,5),(1,6),
  (15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),(7,12),
  (11,13),(14,13),(2,14),(9,15)]

theorem route21 : Walk 17 29 start state21 21 :=
  insert_one route20 (4, 11) (by decide +kernel)

def state22 : Board := [
  (12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),
  (1,14),(16,2),(6,0),(7,0),(13,1),(5,3),(8,3),(5,4),(11,5),
  (1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),
  (7,12),(11,13),(14,13),(2,14),(9,15)]

theorem route22 : Walk 17 29 start state22 22 :=
  insert_one route21 (12, 2) (by decide +kernel)

def state23 : Board := [
  (12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),
  (1,14),(16,2),(6,0),(7,0),(13,1),(5,3),(8,3),(5,4),(11,5),
  (1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(3,10),(2,11),
  (7,12),(11,13),(14,13),(9,15)]

theorem route23 : Walk 17 29 start state23 23 :=
  remove_one route22 (2, 14) (by decide +kernel)

def state24 : Board := [
  (12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),
  (1,14),(16,2),(6,0),(7,0),(13,1),(5,3),(8,3),(5,4),(11,5),
  (1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(2,11),(7,12),
  (11,13),(14,13),(9,15)]

theorem route24 : Walk 17 29 start state24 24 :=
  remove_one route23 (3, 10) (by decide +kernel)

def state25 : Board := [
  (6,16),(12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),
  (4,15),(1,14),(16,2),(6,0),(7,0),(13,1),(5,3),(8,3),(5,4),
  (11,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(2,11),
  (7,12),(11,13),(14,13),(9,15)]

theorem route25 : Walk 17 29 start state25 25 :=
  insert_one route24 (6, 16) (by decide +kernel)

def state26 : Board := [
  (6,16),(12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),(10,16),
  (4,15),(1,14),(16,2),(6,0),(13,1),(5,3),(8,3),(5,4),(11,5),
  (1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(2,11),(7,12),
  (11,13),(14,13),(9,15)]

theorem route26 : Walk 17 29 start state26 26 :=
  remove_one route25 (7, 0) (by decide +kernel)

def state27 : Board := [
  (2,10),(6,16),(12,2),(4,11),(13,5),(10,1),(0,10),(8,9),(16,12),
  (10,16),(4,15),(1,14),(16,2),(6,0),(13,1),(5,3),(8,3),(5,4),
  (11,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),(2,11),
  (7,12),(11,13),(14,13),(9,15)]

theorem route27 : Walk 17 29 start state27 27 :=
  insert_one route26 (2, 10) (by decide +kernel)

def state28 : Board := [
  (7,14),(2,10),(6,16),(12,2),(4,11),(13,5),(10,1),(0,10),(8,9),
  (16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(13,1),(5,3),(8,3),
  (5,4),(11,5),(1,6),(15,6),(3,7),(15,7),(0,8),(12,8),(14,9),
  (2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route28 : Walk 17 29 start state28 28 :=
  insert_one route27 (7, 14) (by decide +kernel)

def state29 : Board := [
  (7,14),(2,10),(6,16),(12,2),(4,11),(13,5),(10,1),(0,10),(8,9),
  (16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(13,1),(5,3),(8,3),
  (5,4),(11,5),(1,6),(15,6),(3,7),(15,7),(12,8),(14,9),(2,11),
  (7,12),(11,13),(14,13),(9,15)]

theorem route29 : Walk 17 29 start state29 29 :=
  remove_one route28 (0, 8) (by decide +kernel)

def state30 : Board := [
  (0,0),(7,14),(2,10),(6,16),(12,2),(4,11),(13,5),(10,1),(0,10),
  (8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(13,1),(5,3),
  (8,3),(5,4),(11,5),(1,6),(15,6),(3,7),(15,7),(12,8),(14,9),
  (2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route30 : Walk 17 29 start state30 30 :=
  insert_one route29 (0, 0) (by decide +kernel)

def state31 : Board := [
  (3,4),(0,0),(7,14),(2,10),(6,16),(12,2),(4,11),(13,5),(10,1),
  (0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(13,1),
  (5,3),(8,3),(5,4),(11,5),(1,6),(15,6),(3,7),(15,7),(12,8),
  (14,9),(2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route31 : Walk 17 29 start state31 31 :=
  insert_one route30 (3, 4) (by decide +kernel)

def state32 : Board := [
  (3,4),(0,0),(7,14),(2,10),(6,16),(12,2),(4,11),(13,5),(10,1),
  (0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),(13,1),
  (5,3),(8,3),(5,4),(11,5),(1,6),(15,6),(3,7),(12,8),(14,9),
  (2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route32 : Walk 17 29 start state32 32 :=
  remove_one route31 (15, 7) (by decide +kernel)

def state33 : Board := [
  (9,7),(3,4),(0,0),(7,14),(2,10),(6,16),(12,2),(4,11),(13,5),
  (10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),(6,0),
  (13,1),(5,3),(8,3),(5,4),(11,5),(1,6),(15,6),(3,7),(12,8),
  (14,9),(2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route33 : Walk 17 29 start state33 33 :=
  insert_one route32 (9, 7) (by decide +kernel)

def state34 : Board := [
  (15,8),(9,7),(3,4),(0,0),(7,14),(2,10),(6,16),(12,2),(4,11),
  (13,5),(10,1),(0,10),(8,9),(16,12),(10,16),(4,15),(1,14),(16,2),
  (6,0),(13,1),(5,3),(8,3),(5,4),(11,5),(1,6),(15,6),(3,7),
  (12,8),(14,9),(2,11),(7,12),(11,13),(14,13),(9,15)]

theorem route34 : Walk 17 29 start state34 34 :=
  insert_one route33 (15, 8) (by decide +kernel)

-- A maximum is reached at floor 29, whereas every path at floor 30
-- stays at size 32 or less. Thus the exact minimum loss from 32 is 3.
theorem exact_barrier :
    Safe 17 start ∧ start.length = 32 ∧ Obstructed 17 3 start ∧
    (∀ u : Board, Safe 17 u → u.length ≤ 34) ∧
    (∃ t : Board, Safe 17 t ∧ t.length = 34 ∧ Walk 17 29 start t 34) ∧
    (∀ t : Board, Path 17 30 start t → t.length ≤ 32) :=
  ⟨certStart, rfl, block, fun _ h => square_bound h,
   ⟨state34,route34.valid.1,rfl,route34⟩, example_17.2.2.2.2⟩

#print axioms exact_barrier
end NoThree.Example17
