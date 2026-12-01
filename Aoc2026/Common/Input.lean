def readInput (file : String) : IO String := do
  let content <- IO.FS.readFile file
  return content

def readInputLines (file : String) : IO (List String) := do
  let content <- IO.FS.readFile file
  let lines := content.splitOn "\n"
  return lines

def parseInputLines {T} (file : String) (parse : String → Option T): IO (List T) := do
  let lines <- readInputLines file
  let parsed := lines.filterMap parse
  return parsed
