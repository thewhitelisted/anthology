import AnthologyWatch.RunSpec
import AnthologyWatch.Witnesses

namespace AnthologyWatch.Examples

def z : Name := 8

def world (t : Table) (out : Nat → Nat := fun _ => 0) : World := ⟨noLocate t, out⟩

def report (ps : List Path) : Batch := ⟨ps, []⟩

def topNote : Table := [([a], file 10 1 1)]
def topLinked : Table := [([a], file 10 1 2), ([z], file 10 1 2)]
def topUnlinked : Table := [([a], file 10 1 3)]

def shortLink : List Moment :=
  [.change (world topLinked) (report [[z], []]),
   .change (world topUnlinked) (report [[z]]),
   .handle (report [[z], []])]

def inFolder : Table := [([d], dir 20), ([d, a], file 10 1 1)]
def linkMade : Table := [([d], dir 20), ([d, a], file 10 1 2), ([z], file 10 1 2)]
def linkRenamed : Table := [([d], dir 20), ([d, a], file 10 1 3), ([c], file 10 1 3)]
def linkChmod : Table := [([d], dir 20), ([d, a], file 10 1 4), ([c], file 10 1 4)]
def linkGone : Table := [([d], dir 20), ([d, a], file 10 1 5)]

def outsideLink : Nat → Nat := fun i => if i = 10 then 1 else 0

def renamedDuringBatch : List Moment :=
  [.change (world linkMade) (report [[z], [d]]),
   .change (world linkRenamed) (report [[z], [c]]),
   .handle (report [[z], [d]]),
   .change (world linkChmod) (report [[c]]),
   .change (world linkGone outsideLink) (report [[c]]),
   .handle (report [[z], [c]])]

def renamedOneBatch : List Moment :=
  [.change (world linkMade) (report [[z], [d]]),
   .change (world linkRenamed) (report [[z], [c]]),
   .change (world linkChmod) (report [[c]]),
   .change (world linkGone outsideLink) (report [[c]]),
   .handle (report [[z], [d], [c]])]

def finalTable (S : Settler) (d0 : World) (ms : List Moment) : Table :=
  (runWith S record (S ⟨[], []⟩ d0 wholeVault, d0) ms).1.table

def finalDisk (S : Settler) (d0 : World) (ms : List Moment) : Table :=
  view (runWith S record (S ⟨[], []⟩ d0 wholeVault, d0) ms).2.fs.entries

def sameRows (x y : Table) : Bool :=
  x.all (fun e => find y e.1 == some e.2) && y.all (fun e => find x e.1 == some e.2)

def current : Settler := settleWith { rootRescans := false, doubtsLinks := false }
def noRootRescan : Settler := settleWith { rootRescans := false }
def noDoubt : Settler := settleWith { doubtsLinks := false }

def stamps (n : Nat) : Nat → Nat := fun _ => n

def knownA : Table := [([a], file 10 1)]
def editedA : Table := [([a], file 10 9 2)]
def renameA : Own := .renamed [a] [b]

def linkPair : Table := [([a], file 10 1), ([b], file 10 1)]
def writeA : Own := .wrote [a] (file 10 2)

def twoFiles : Table := [([a], file 10 1), ([b], file 11 1)]
def twoFilesTouched : Table := [([a], file 10 2 2), ([b], file 11 1 5)]

def twice : List (Path × Meta) := [([a], file 10 2), ([a], file 11 3)]
def oneFolder : List (Path × Meta) := [([d, a], file 10 1), ([d, b], file 11 1)]
def otherFolder : Table := [([a], file 10 1), ([d], dir 20), ([d, b], file 10 1)]
def apartFolder : Table := [([a], file 10 1), ([d], dir 20), ([d, b], file 12 1)]
def intoFolder : List (Path × Meta) := [([a], file 11 2)]

def goneRun : List Moment :=
  [.change (world []) (report [[a]]), .own renameA (stamps 5) (report []), .handle (report [[a]])]

def sameInodeRun : List Moment := [.own renameA (stamps 5) (report [])]

def ownWriteRun : List Moment := [.own writeA (stamps 3) (report [[a], [b]]), .handle (report [[a], [b]])]

def ownRenameRun : List Moment :=
  [.change (world editedA) (report [[a]]), .own renameA (stamps 5) (report [[a], [b]]),
   .handle (report [[a], [b]])]

def nestedBefore : Table := [([d], dir 20), ([d, x], dir 21), ([d, x, a], file 10 1), ([a], file 10 1)]
def nestedAfter : Table := [([e], dir 20), ([e, x], dir 21), ([e, x, a], file 10 1), ([a], file 10 1)]

def nestedRun : List Moment := [.change (world nestedAfter) (report [[d], [e]]), .handle (report [[d], [e]])]

def movedOver : Table := [([d], dir 20), ([d, x], dir 21), ([a], file 10 1 2), ([d, z], file 10 1 2)]

def displacedRun : List Moment :=
  [.change (world movedOver) (report [[d, x, a], [d, z]]),
   .own (.wrote [d, x, a] (file 100 3)) (stamps 3) (report [[d, x, a]]),
   .handle (report [[d, x, a]]),
   .own (.renamed [d, x, a] [d, z]) (stamps 4) (report [[d, x, a], [d, z]]),
   .handle (report [[d, x, a], [d, z]])]

def folderBefore : Table := [([d], dir 20), ([d, a], file 10 1)]
def folderAfter : Table := [([d], ⟨20, .dir, 1, 1⟩), ([d, a], file 10 1), ([d, b], file 11 1)]

def folderRun : List Moment := [.change (world folderAfter) (report [[d, b]]), .handle (report [[d, b]])]

def folderStamped : Table := [([d], ⟨20, .dir, 5, 0⟩), ([d, a], file 10 1)]
def removeInFolder : Own := .removed [d, a]

end AnthologyWatch.Examples
