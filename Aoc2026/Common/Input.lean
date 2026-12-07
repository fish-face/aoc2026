def readInput (file : String) : IO String := do
  let content <- IO.FS.readFile file
  return content

def readInputB (file : String) : IO ByteArray := do
  let content <- IO.FS.readBinFile file
  return content

def readInputLines (file : String) : IO (List String) := do
  let content <- IO.FS.readFile file
  let lines := content.splitOn "\n"
  return lines

def parseInputLines {T} (file : String) (parse : String → Option T): IO (List T) := do
  let lines <- readInputLines file
  let parsed := lines.filterMap parse
  return parsed

def splitBytes (bytes : ByteArray) (sep : UInt8) : Array ByteArray := Id.run do
  let mut chunks := #[]
  let mut start := 0
  for i in [0:bytes.size] do
    if bytes[i]! == sep then
      chunks := chunks.push (bytes.extract start i)
      start := i + 1
  return chunks.push (bytes.extract start bytes.size)

def readInputLinesB (file : String) : IO (Array ByteArray) := do
  let content <- IO.FS.readBinFile file
  let lines := splitBytes content '\n'.toUInt8
  return lines
